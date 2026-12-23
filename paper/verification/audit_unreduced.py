"""Check all ordered triples for p=7, and new small-integer rows for p=3.
No cyclic normalization of codewords. The full lift count here only uses
three choices per coordinate. All calls are exact. No optimization library.
"""
from collections import Counter
from itertools import product
from fractions import Fraction as Q
from math import prod,ceil
from functools import cache,lru_cache
from pathlib import Path
import json
import ast

if not __debug__:raise SystemExit('Keep assertions enabled')
HERE=Path(__file__).resolve().parent

# Each triple is (tag, index, multiplier).  For the first group the
# binary polynomials only use the outside m-complement.  Tag 5 signed.
SMALL={
    11:(147,98637,[(0,1,153),(0,2,77),(0,3,63),(0,4,21),(0,5,15),(4,50,504),(4,56,504)]),
    12:(84,66156,[(0,1,106),(0,2,74),(0,3,60),(0,4,36),(0,5,21),(0,6,9),(4,48,2016)]),
    13:(70,31898,[(0,1,90),(0,2,56),(0,3,48),(0,4,21),(0,5,15),(4,52,1008)]),
    14:(40,27880,[(0,1,38),(0,2,24),(0,3,19),(0,4,8),(0,5,5),(4,44,560),(4,50,240),(4,56,240)]),
    15:(4,1532,[(0,1,4),(0,2,3),(0,3,3),(0,4,2),(0,5,2),(0,6,1),(0,7,1),(4,42,128),(4,48,128)]),
    16:(16,5584,[(0,1,19),(0,2,16),(0,3,14),(0,4,8),(0,5,5),(4,46,480),(4,52,480)]),
    17:(7,6457,[(0,1,6),(0,2,5),(0,3,4),(0,4,3),(0,5,2),(0,6,1),(4,44,448),(4,50,64),(4,56,64)]),
    (18, 15):(5,43,[(1,0,2),(3,0,2),(4,48,8),(5,1,1)]),
    (18, 16):(0,-15,[(4,42,8),(4,54,1),(5,-1,2)]),
    (18, 17):(2,-17,[(4,42,8),(4,54,1),(5,-1,2)]),
    (18, 18):(4,-19,[(4,42,8),(4,54,1),(5,-1,2)]),
    (19, 16):(8,152,[(0,2,1),(5,1,2)]),
    (19, 17):(7,153,[(0,2,1),(5,1,1)]),
    (19, 18):(7,153,[(0,2,1)]),
    (19, 19):(8,152,[(0,2,1),(5,-1,1)]),
    (20, 17):(5,187,[(0,2,1),(5,1,3)]),
    (20, 18):(7,335,[(0,2,1),(4,44,16),(4,56,2)]),
    (20, 19):(8,334,[(0,2,1),(4,44,16),(4,56,2),(5,-1,1)]),
    (20, 20):(10,332,[(0,2,1),(4,44,16),(4,56,2),(5,-1,2)]),
    (21, 18):(66,5310,[(0,2,14),(0,3,3),(5,1,40)]),
    (21, 19):(14,1330,[(0,2,4),(2,1,1),(2,2,3),(5,1,6)]),
    (21, 20):(14,1714,[(0,2,7),(4,42,168),(4,54,24)]),
    (21, 21):(21,1707,[(0,2,7),(4,42,168),(4,54,24),(5,-1,7)]),
    (22, 19):(37,5339,[(0,2,11),(0,3,3),(5,1,29)]),
    (22, 20):(2,430,[(0,2,1),(3,0,2),(3,2,1),(4,46,48)]),
    (22, 21):(106,15574,[(0,2,7),(3,0,82),(3,2,4),(3,3,3),(4,46,552),(4,52,272),(4,58,24),(5,-1,24)]),
    (22, 22):(15,3642,[(0,2,3),(4,46,72),(4,52,32),(4,58,9),(5,-1,6)]),
    (23, 20):(16,5360,[(0,2,8),(0,3,3),(5,1,21)]),
    (23, 21):(49,21391,[(0,2,14),(0,3,7),(2,2,14),(4,44,448),(4,56,64),(5,1,21)]),
    (23, 22):(49,21391,[(0,2,21),(2,3,7),(4,44,448),(4,56,64)]),
    (23, 23):(553,271319,[(0,2,161),(0,4,21),(4,44,3584),(4,56,512),(5,-1,63)]),
    (24, 21):(84,48300,[(0,2,41),(0,3,15),(0,4,3),(5,1,85)]),
    (24, 22):(7,5865,[(0,2,3),(0,3,1),(3,0,7),(3,2,3),(3,3,1),(4,48,128),(4,54,112)]),
    (24, 23):(23,20441,[(0,2,3),(3,0,41),(3,2,5),(3,3,2),(4,42,440),(4,48,416),(4,54,232),(4,60,16),(5,-1,18)]),
    (24, 24):(66,66078,[(0,2,22),(0,4,3),(4,42,1920),(4,48,256),(4,54,320),(4,60,32),(5,-1,16)]),
}

@lru_cache(maxsize=100000)
def alternatives(count,p,dmax):
    # Index 2d+e is the number of choices increasing the layer by
    # 4*p*d and changing the parity by e. The first coordinate starts
    # at either one of two nearest values when |b|=p.
    v=[1]+[0]*(2*dmax+1)
    for b,n in enumerate(count):
        for i in range(n):
            u=v.copy()
            for q in (p+b,p-b):
                if q>dmax:continue
                for d in range(dmax-q+1):
                    u[2*(d+q)+1]+=v[2*d]
                    u[2*(d+q)]+=v[2*d+1]
            v=u
    return tuple(v)

def both(p,n,x,k):
    assert p in (3,7) and 1<=k<p and len(n)==len(x)==(2 if p==3 else 3)
    assert sum(n)==24 and not sum(x)%2 and all(0<=w<=r for w,r in zip(x,n))
    cap=(36*p*p-1)//5
    assert cap<(3*p)**2
    # Nearest b chosen in (-p,p]. The other two candidates are b+/-2p.
    count=[0]*(p+1)
    base=0
    for j,(r,w) in enumerate(zip(n,x),int(p==7)):
        for c,m in ((0,r-w),(1,w)):
            a=2*k*j+p*c
            b=p-(p-a)%(2*p)
            assert -p<b<=p and (a-b)%(2*p)==0
            base+=m*b
            count[abs(b)]+=m
    assert base%2==0 and sum(count)==24
    y=sum(i*i*r for i,r in enumerate(count))
    if y>cap:return {},{}
    D=(cap-y)//(4*p)
    assert 0<=D<=12
    v=alternatives(tuple(count),p,D)
    result=[]
    for h in (0,1):
        e=(h-base//2)%2
        result.append({y+4*p*d:v[2*d+e] for d in range(D+1) if v[2*d+e]})
    return tuple(result)

@cache
def binary(n,w):
    assert 0<=w<=n
    a=[1]
    for j in range(n):
        t=(n-2*w)*a[-1]-((n+1-j)*a[-2] if j else 0)
        z,r=divmod(t,j+1)
        assert not r
        a.append(z)
    return tuple(a)

def load_data():
    # All 77 capacities are independently verified in audit_lifts.py.
    src=json.loads((HERE/'layer_prices.json').read_text(encoding='utf-8-sig'))
    bounds={int(p):{int(s):v for s,(v,_) in row.items()} for p,row in src.items()}
    assert set(bounds)=={3,7} and sum(map(len,bounds.values()))==77
    t=ast.parse((HERE/'review_groups.py').read_text(encoding='utf-8-sig'))
    raw,=[ast.literal_eval(a.value) for a in t.body if isinstance(a,ast.Assign)
          and isinstance(a.targets[0],ast.Name) and a.targets[0].id=='PRICES']
    prices={k:v for k,v in raw.items() if len(k)==3}
    assert len(prices)==109
    return bounds,prices

def check_gen7(n,prices):
    # An integer multiplier proposal is just a list of rows to try.
    # Send it back to THIS ordered triple and verify every column anew.
    # In particular no transformation of h is assumed in this proof.
    orders=((0,1,2),(2,0,1),(1,2,0))
    m,t=min((tuple(n[i] for i in order),t) for t,order in enumerate(orders))
    row=[]
    for (kind,arg),r in prices[m]:
        assert kind in (0,4) and type(r)==int and r>0
        if kind==4:
            i,s=arg
            k=(2**t*i)%7
            arg=(min(k,7-k),s)
        elif isinstance(arg,tuple):
            assert len(arg)==3
            arg=tuple(arg[orders[t].index(i)] for i in range(3))
        row.append((kind,arg,r))
    return row

def systems(p,n,caps,price,counts,s=None):
    m=n[1]
    if p==7:
        assert s is None
        rates=check_gen7(n,price)
    elif m>=11:
        proof=SMALL[(m,s) if s else m]
        rates=proof[2]
    else:rates=[]
    target=1<<(m-14) if s else 1024
    shape=(0,s) if s else n
    if s:
        assert p==3 and 18<=m<=24
        assert sum(ceil(Q(8,1<<j)) for j in range(m-14))==m-3<=s<=m
    def masses(x):
        d=[{},{}]
        for k in range(1,(p+1)//2):
            u,v=both(p,n,x,k)
            for z,q in zip(d,(u,v)):
                for r,t in q.items():z[k,r]=t
        return d
    zero=(0,)*len(n)
    origin=masses(zero)[0]
    def fails(a,b):
        if any(7*r<32*p*p for k,r in a):return 'short'
        if any(t+b.get((k,r),0)>caps[r] for (k,r),t in a.items()):return 'capacity'
        return ''
    if fails(origin,{}):
        assert not rates and s is None
        counts['zero word']+=1
        return Q(0)
    assert rates
    counts['remaining systems']+=1
    def column(x,h,z):
        w=sum(x)
        value=0
        for tag,a,r in rates:
            assert type(r)==int and r>0
            if tag==4:
                k,j=a if p==7 else (1,a)
                assert 1<=k<=(p-1)//2 and j in caps
                value+=r*z.get((k,j),0)
            elif tag==5:
                # Every active coordinate is balanced, including the zero
                # word in the sum. No target size appears in this row.
                assert s and a in (-1,1)
                value+=r*a*(2*w-s)
            else:
                assert 0<=tag<=3 and (not tag or s)
                if p==7:
                    if isinstance(a,int):
                        assert 0<=a<=24
                        F=binary(24,w)[a]
                    else:
                        assert len(a)==3 and all(0<=j<=t for j,t in zip(a,n))
                        F=prod(binary(t,u)[j] for j,t,u in zip(a,n,x))
                elif s:
                    assert 0<=a<=s
                    F=binary(s,w)[a]
                else:
                    assert 0<=a<=n[0]
                    F=binary(n[0],x[0])[a]
                F*=(-1)**((tag//2)*(w//2)+(tag%2)*h)
                value-=r*F
        return value
    b=sum(r*caps[a[1] if p==7 else a] for tag,a,r in rates if tag==4)
    b-=column(zero,0,origin)
    rmin=None
    for x in product(*(range(i+1) for i in shape)):
        if sum(x)<8 or sum(x)%2:continue
        for h,z in enumerate(masses(x)):
            why=fails(z,origin)
            if p==3 and m in (15,16) and not x[0]:assert why
            if why:
                counts[why]+=1
                continue
            counts['used']+=1
            r=column(x,h,z)
            assert r>=0 and (target-1)*r>b
            rmin=min(rmin,r) if rmin is not None else r
    assert rmin is not None
    if p==3:
        assert (rmin,b)==proof[:2]
    if b<0:
        assert p==3 and m==18 and s in (16,17,18)
        return Q(0)
    assert rmin>0
    return 1+Q(b,rmin)


def fractional(caps):
    # Exact optimum of the size-free relaxation for (m,s)=(18,15).
    counts={(0,0):5,(8,0):15,(8,1):20,(10,0):4,(10,1):4} # times 5
    col=Counter()
    lifts={}
    for w in range(0,16,2):
        if w and w<8:continue
        for h in range(2 if w else 1):
            z=both(3,(6,18),(0,w),1)[h]
            if any(7*i<32*9 or u>caps[i] for i,u in z.items()):continue
            lifts[w,h]=z
            for i,u in z.items():col[i]+=u*counts[w,h]
    assert lifts=={(0,0):{},(8,0):{48:1},(8,1):{60:10},(10,0):{54:8},(10,1):{42:1}}
    assert all(v<=5*caps[i] for i,v in col.items())
    assert all(counts[w,h]<=5*(caps[i]//u) for (w,h),z in lifts.items() for i,u in z.items())
    for j in range(16):
        for mode in range(4):
            assert sum(v*binary(15,w)[j]*(-1)**((mode//2)*(w//2)+(mode%2)*h)
                       for (w,h),v in counts.items())>=0
    assert sum(v*(2*w-15) for (w,h),v in counts.items())==0
    total=Q(sum(counts.values()),5)
    assert total==Q(48,5)
    def row(w,h):
        return 8*lifts[w,h].get(48,0)-2*((-1)**h+(-1)**(h+w//2))+2*w-15
    assert all(row(w,h)==(5 if w else -19) for w,h in counts)
    assert 5*(total-1)==8*caps[48]-row(0,0)==43
    # Reconstruct the old size-16 conditional coefficient as a diagnostic.
    def previous(w,h):
        return 20000*lifts[w,h].get(48,0)-10000*(-1)**h+333*(30*w-240 if w else 0)
    assert min(previous(w,h) for w,h in counts if w)==9980
    assert 20000*caps[48]-previous(0,0)==70000
    assert 1+Q(70000,9980)<total<16
    assert sum(v*(30*w-240) for (w,h),v in counts.items() if w)==5*96
    print('Size-free fractional optimum',total,'conditional-row residual',96)

def run():
    caps,prices=load_data()
    fractional(caps[3])
    c3=Counter()
    c7=Counter()
    high={}
    for a in range(25):
        for b in range(25-a):
            n=(a,b,24-a-b)
            high[n]=systems(7,n,caps[7],prices,c7)
    assert len(high)==325
    assert max(high.values())==Q(492644529,499921)
    assert [n for n in high if high[n]==max(high.values())]==[(2,8,14),(8,14,2),(14,2,8)]
    print('All 325 ordered triples, no column reduction',dict(c7))
    print('Largest order-seven bound',max(high.values()))
    three={}
    for m in range(1,25):
        n=(24-m,m)
        if m<18:
            three[m]=systems(3,n,caps[3],prices,c3)
        else:
            for s in range(m-3,m+1):
                three[m,s]=systems(3,n,caps[3],prices,c3,s)
    assert len(three)==45 and all(three[m]==0 for m in range(1,11))
    assert set(SMALL)==set(three)-set(range(1,11))
    print('All 45 order-three cases',dict(c3))
    print('Order three, m=11..17, rounded UP',[ceil(three[m]) for m in range(11,18)])
    for m in range(18,25):
        y=[three[m,s] for s in range(m-3,m+1)]
        assert max(y)<1<<(m-14)
        print(m,'rounded UP',[ceil(x) for x in y],'target',1<<(m-14))
    assert max(k for a,b,row in SMALL.values() for i,j,k in row)==3584
    print('Size-independent certificates for p=3 passed.')

if __name__=='__main__':run()
