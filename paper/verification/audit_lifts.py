"""Reconstruct all odd-order lifts by a mod-four filter on the actual numerators.
The standalone derivation consumes numerical multipliers only. See also
audit_compare.py for a type-by-type comparison with the older routines.
"""
import ast
import json
from collections import Counter
from fractions import Fraction as R
from functools import cache
from itertools import product
from math import ceil, comb, isqrt, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
HERE=Path(__file__).resolve().parent
SHIFT=44
BASE=1<<SHIFT
assert 2*3**24<BASE


def profiles(p):
    if p==3:
        for i in range(24):yield (i,24-i)
    else:
        assert p==7
        for i in range(25):
            for j in range(25-i):
                yield (i,j,24-i-j)


def words(n):
    for x in product(*(range(t+1) for t in n)):
        w=sum(x)
        if w==0:yield x,0
        elif w>=8 and w%2==0:
            yield x,0
            yield x,1


@cache
def factor(p,r,count):
    # The true coordinate is a/(2p). Enumerate a, not its integer part.
    cap=(36*p*p-1)//5
    radius=isqrt(cap)
    vals=[a for a in range(-radius,radius+1) if (a-r)%(2*p)==0]
    assert 1<=len(vals)<=3
    low=min(a*a for a in vals)
    t=u=0
    for a in vals:
        d,z=divmod(a*a-low,4*p)
        assert z==0 and d>=0 and a%2==r%2
        term=BASE**d
        t+=term
        u+=term if a%4<2 else -term       # real sign in i^a
    return low*count,t**count,u**count


def enumerate_layers(p,n,x,k):
    # h=0,1 are the two possible values of the linear function on a word.
    # The h=1 case for the zero word is only used as a negative test.
    assert p in (3,7) and sum(n)==24 and all(0<=a<=b for a,b in zip(x,n))
    assert sum(x)%2==0 and 1<=k<p and len(x)==len(n)==(2 if p==3 else 3)
    parity=sum(x)//2%2
    triples=[]
    for j,(size,w) in enumerate(zip(n,x),int(p==7)):
        for r,q in ((2*k*j,size-w),(2*k*j+p,w)):
            if q:triples.append(factor(p,r%(2*p),q))
    s0=sum(t[0] for t in triples)
    cut=(36*p*p-1)//5
    if s0>cut:return {},{}
    m=(cut-s0)//(4*p)+1
    mask=(1<<(SHIFT*m))-1
    P=1
    U=(-1)**parity
    for s,t,u in triples:
        P=P*t&mask
        U=U*u&mask
    def decode(t):
        t&=mask
        out={}
        for i in range(m):
            value=t&(BASE-1)
            assert value%2==0 and 0<=value<=2*3**24
            if value:out[s0+4*p*i]=value//2
            t>>=SHIFT
        assert not t
        return out
    return decode(P+U),decode(P-U)


def trace_kernel(t,j):
    # Coefficient of r^j in (1-2rt+r^2)^(-11).
    # For each (x,y) use the zonal polynomial normalized at 1.
    return sum(comb(10+j-i,10)*comb(j-i,i)*(-1)**i*(2*t)**(j-2*i)
               for i in range(j//2+1))/comb(21+j,j)


def capacities():
    # A positive semidefinite kernel plus an independent trace inequality
    # gives diagonal D and off-diagonal bound -1, so N<=D+1.
    data=json.loads((HERE/'layer_prices.json').read_text(encoding='utf-8'))
    caps={}
    trials=0
    for p in (3,7):
        for s in range(0,(36*p*p-1)//5+1,2):
            if 7*s<32*p*p:continue
            length=R(s,4*p*p)
            b=R(1,24)+(2/length-1-R(49,1600))**2/R(273,500)
            expected,mix=data[str(p)][str(s)]
            assert 0<b<=1
            Y=[R(0)]*9
            for i,num,den in mix:
                assert 0<=i<=8 and num>0 and den>0
                Y[i]+=R(num,den)
            def f(t):
                return Y[0]*(t*t-b)+sum(Y[i]*trace_kernel(t,i) for i in range(1,9))
            for d in range(2,8):
                if d<=4*length-R(8,7):
                    trials+=1
                    assert f(1-d/(2*length))<=-1
            assert 4*length-R(8,7)<8
            cap=f(R(1))+1
            assert cap>=1 and expected==cap.numerator//cap.denominator
            caps[p,s]=expected
    assert len(caps)==77
    assert trials==247
    print('Layer bounds and off-diagonal tests',len(caps),trials)
    return caps


@cache
def kraw(n,x,j):
    # Evaluate using counts of subsets meeting x in an even / odd number.
    assert 0<=j<=n and 0<=x<=n
    return comb(n,j)-2*sum(comb(x,u)*comb(n-x,j-u) for u in range(1,j+1,2))


def load_prices():
    # Pure data. No functions or formulas are taken from these files.
    tree=ast.parse((HERE/'review_groups.py').read_text(encoding='utf-8-sig'))
    return {a.targets[0].id:ast.literal_eval(a.value)
            for a in tree.body if isinstance(a,ast.Assign) and isinstance(a.targets[0],ast.Name)
            and a.targets[0].id in ('PRICES','SHORT')}


def rotated(v):
    return (v[2],v[0],v[1])


def layers(p,n,x,h):
    z={}
    for k in range(1,(p+1)//2):
        z.update({(k,s):v for s,v in enumerate_layers(p,n,x,k)[h].items()})
    return z


def certify(p,n,rates,caps,support=None):
    # Work under the hypothesis of exactly B words. For the shortened
    # code, the scalar test using 2(B-1)w-Bs has that hypothesis.
    B=1024
    shape=n
    if support is not None:
        assert p==3 and n[1]>=18 and n[1]-3<=support<=n[1]
        B=1<<(n[1]-14)
        shape=(0,support)
    zero=(0,)*len(n)
    M0=layers(p,n,zero,0)
    def reason(a,b):
        if any(7*s<32*p*p for k,s in a):return 'short'
        if any(t+b.get((k,s),0)>caps[p,s] for (k,s),t in a.items()):return 'full'
    if reason(M0,{}):
        assert not rates and support is None
        return R(0),{},None
    assert rates
    # Each summand may be read as a single inequality on ALL codewords.
    # The column of the zero word is included explicitly and then moved
    # to the other side. A weight identity is used on nonzero words only.
    def coefficient(x,h,M):
        v=0
        for (tag,arg),rate in rates:
            assert type(rate)==int and rate>0
            if tag==4:
                k,s=arg
                assert 1<=k<=(p-1)//2 and (p,s) in caps
                v+=rate*M.get(arg,0)
            elif tag==5:
                assert support is not None and arg in ((-1,),(1,))
                if x!=zero:v+=rate*arg[0]*(2*(B-1)*sum(x)-B*support)
            else:
                assert tag in (0,1)
                if type(arg)==int:
                    assert support is None
                    f=kraw(24,sum(x),arg)
                else:
                    assert len(arg)==len(shape)
                    f=prod(kraw(i,j,t) for i,j,t in zip(shape,x,arg))
                v-=rate*(-1 if h and tag else 1)*f
        return v
    rhs=sum(rate*caps[p,arg[1]] for (tag,arg),rate in rates if tag==4)
    rhs-=coefficient(zero,0,M0)
    classes=Counter()
    best=None
    for x,h in words(shape):
        if x==zero:continue
        M=layers(p,n,x,h)    # n, NOT shape. Deleted positions contribute.
        why=reason(M,M0)
        if why:
            classes[why]+=1
            continue
        classes['kept']+=1
        a=coefficient(x,h,M)
        assert a>0 and (B-1)*a>rhs>=0,(n,support,x,h,a,B,rhs)
        if best is None or a<best[0]:best=(a,x,h)
    assert best and sum(classes.values())+1==sum(1 for z in words(shape))
    return R(rhs,best[0])+1,classes,(best,rhs,B)


def check_odd():
    cap=capacities()
    data=load_prices()
    hp,sp=data['PRICES'],data['SHORT']
    used=set()
    usedshort=set()
    hi={}
    p3={}
    total=Counter()
    for p in (3,7):
        for n in profiles(p):
            m=n[1]
            if p==7:
                if min(n,rotated(n),rotated(rotated(n)))!=n:continue
                used.add(n)
                v,c,meta=certify(p,n,hp[n],cap)
                total.update(c)
                hi[n]=v
                if n==(2,8,14):
                    assert c=={'short':115,'full':23,'kept':194}
                    assert meta==((999842,(2,6,10),0),984289216,1024)
            elif m<18:
                used.add(n)
                p3[m],c,meta=certify(p,n,hp[n],cap)
                total.update(c)
            else:
                assert sum(ceil(R(8,1<<i)) for i in range(m-14))==m-3
                for s in range(m-3,m+1):
                    usedshort.add((m,s))
                    p3[m,s],c,meta=certify(p,n,sp[m,s],cap,s)
                    total.update(c)
                    assert p3[m,s]<1<<(m-14)
    assert set(hp)==used and set(sp)==usedshort
    assert len(hi)==109 and sum(t==0 for t in hi.values())==29
    assert max(hi.values())==R(492644529,499921)<1024
    assert max(hi,key=hi.get)==(2,8,14)
    assert len(p3)==45 and all(p3[m]==0 for m in range(1,11))
    small=[ceil(p3[m]) for m in range(11,18)]
    large=[max(ceil(p3[m,s]) for s in range(m-3,m+1)) for m in range(18,25)]
    assert small==[673,789,458,680,844,350,919]
    assert large==[9,23,49,124,245,492,955]
    print('Excluded profiles, order 7',len(hi),'zero',29,'largest bound',max(hi.values()))
    print('Excluded cases, order 3',len(p3),'including shortened',len(usedshort))
    assert total=={'kept':19801,'short':8670,'full':2353}
    print('Nonzero columns within the 115 nontrivial systems',dict(total))
    print('All integer multipliers verified against the new lift counts.')


if __name__=='__main__':check_odd()
