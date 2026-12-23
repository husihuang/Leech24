"""Cross-check the odd-order counting in Appendix B from the full theta
polynomial of each congruence class, including the lift parity.
Only standard-library modules and the parameters of verify_finite are used.
"""
from fractions import Fraction as R
from functools import lru_cache
from itertools import product
from math import comb, factorial, isqrt, prod, ceil, floor
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_finite import CERT  # Only the integer multipliers for p=7.


@lru_cache(None)
def single(p,r):
    # |r| <= 25 for p=7, <= 5 for p=3. All omitted shifts exceed the cutoff.
    u=isqrt((36*p*p-1)//5)
    return tuple(((2*p*j+r)**2,j%2) for j in range(-4,4)
                 if abs(2*p*j+r)<=u)

def layers(p,n,bits,h,k=1):
    # Numerators of lift coordinates over 2p. The first block is the
    # zero-residue block for p=3, and residue 1 for p=7.
    assert (p,k) in ((3,1),(7,1),(7,2),(7,3))
    assert len(n)==len(bits) and sum(n)==24 and sum(bits)%2==0
    base=int(p==7)
    counts=[]
    for i,(m,w) in enumerate(zip(n,bits),base):
        assert 0<=w<=m
        for a in range(2):
            number=w if a else m-w
            if number:
                counts.extend([single(p,2*k*i+p*a)]*number)
    parity=(k*sum((i+base)*m for i,m in enumerate(n))+sum(bits)//2+h)%2
    cutoff=(36*p*p-1)//5
    least=sum(min(x for x,y in b) for b in counts)
    if least>cutoff:return {}
    d={(0,0):1}
    slack=cutoff-least
    for b in counts:
        m=min(x for x,y in b)
        new={}
        for t,j in b:
            if t-m>slack:continue
            for (e,h0),v in d.items():
                s=t-m+e
                if s<=slack:
                    new[s,h0^j]=new.get((s,h0^j),0)+v
        d=new
    f={s+least:v for (s,e),v in d.items() if e==parity}
    if f and 7*min(f)<32*p*p:return None
    return f

def possible(n):
    yield (0,)*len(n),0
    for x in product(*(range(m+1) for m in n)):
        if sum(x)>=8 and sum(x)%2==0:
            yield x,0
            yield x,1

def triples():
    return sorted(set(min((x,y,24-x-y),(y,24-x-y,x),(24-x-y,x,y))
                     for x in range(25) for y in range(25-x)))


def basis(l):
    # Normalized zonal polynomials by their explicit harmonic expansion.
    b=R(1,24)+((2/l-1-R(74,2400))/R(3,4))**2
    assert 0<b<=1
    costs=[1-b]+[R(1)]*8
    table=[]
    def kernel(t,j):
        f=sum((-1)**i*R(factorial(10+j-i),factorial(10)*factorial(i)*factorial(j-2*i))
              *(2*t)**(j-2*i) for i in range(j//2+1))
        return f/comb(21+j,j)
    for s in range(2,floor(4*l-R(8,7))+1):
        z=1-s/(2*l)
        table.append([b-z*z]+[-kernel(z,i) for i in range(1,9)])
    return table,costs

# Candidate supports of nonnegative dual solutions and the distances where
# the dual constraint is tight. Feasibility is checked at ALL distances.
BASES=(
    ((0,), (3,)), ((0,), (2,)), ((0,1),(2,4)), ((0,3),(2,5)),
    ((0,3,5),(2,4,5)), ((0,1,3,5),(2,3,4,5)), ((0,1,5,6),(2,3,4,5)),
    ((0,3,6),(2,3,4)), ((0,4,6),(2,3,4)), ((0,1,3,5,6),(2,3,4,5,6))
)

def solve(t):
    n=len(t)
    for j in range(n):
        p=next((i for i in range(j,n) if t[i][j]),None)
        if p is None:return None
        t[p],t[j]=t[j],t[p]
        v=t[j]=[u/t[j][j] for u in t[j]]
        for i in range(n):
            if i!=j:
                t[i]=[a-t[i][j]*b for a,b in zip(t[i],v)]
    return [z[-1] for z in t]

@lru_cache(None)
def cap(l):
    assert R(8,7)<=l<R(9,5)
    rows,cost=basis(l)
    upper=[]
    for cols,active in BASES:
        if max(active)>len(rows)+1:continue
        u=solve([[rows[i-2][j] for j in cols]+[R(1)] for i in active])
        if u is None or min(u)<0:continue
        def dot(row):return sum(row[i]*v for i,v in zip(cols,u))
        if min(map(dot,rows))>=1:
            upper.append(floor(1+dot(cost)))
    return min(upper)

@lru_cache(None)
def kr(n,w,j):
    a,b=0,1
    for i in range(j):
        b1=(n-2*w)*b-(n-i+1)*a
        assert b1%(i+1)==0
        a,b=b,b1//(i+1)
    return b

def matrix(p,n,degree):
    masks=[a for a in product(*(range(min(i,degree)+1) for i in n))
           if 0<sum(a)<=degree]
    def terms(x,h):
        v=[prod(kr(i,w,j) for i,w,j in zip(n,x,a)) for a in masks]
        v.extend(kr(24,sum(x),i) for i in range(degree+1,13))
        return v+[(-1)**h*t for t in [1]+v]
    def group(x,h):
        return [layers(p,n,x,h,k) for k in range(1,(p+1)//2)]
    zero=(0,)*len(n)
    first=group(zero,0)
    if None in first:return None
    keep=[]
    for x,h in possible(n):
        if x==zero:continue
        y=group(x,h)
        if None not in y:keep.append((terms(x,h),y))
    cols=[(k,l) for k,z in enumerate(first)
          for l in sorted(set(z).union(*(y[k] for v,y in keep)))]
    bound=terms(zero,0)+[cap(R(l,4*p*p))-first[k].get(l,0) for k,l in cols]
    if min(bound)<0:return None
    rows=[[-t for t in v]+[y[k].get(l,0) for k,l in cols] for v,y in keep]
    return bound,rows

def check(p,n,entry):
    degree,weights=entry
    a=matrix(p,n,degree)
    if a is None:
        assert not weights
        return 0
    b,rows=a
    assert weights and rows and all(0<=i<len(b) and t>0 for i,t in weights)
    def dot(v):
        assert len(v)==len(b)
        return sum(v[i]*t for i,t in weights)
    high=dot(b)
    low=min(map(dot,rows))
    assert 1023*low>high>=0,(p,n,low,high)
    return 1+R(high,low)


def shortened(m,s):
    # A subcode of dimension m-14 supported inside the m-set.
    n=1<<(m-14)
    types=[]
    for w in range(8,s+1,2):
        for h in (0,1):
            vals=layers(3,(24-m,m),(0,w),h)
            if vals is None:continue
            upper=min([n-1]+[cap(R(l,36))//a for l,a in vals.items()])
            if upper:types.append((w,h,upper,vals))
    assert types
    def vec(f):return [f(w,h) for w,h,z,v in types]
    def eq(f,a):
        x=vec(f)
        return [x+[a],[-v for v in x]+[-a]]
    rows=eq(lambda w,h:1,n-1)
    rows+=eq(lambda w,h:w,s*n//2)
    for j,(_,_,z,_) in enumerate(types):
        if z<n-1:rows.append([-int(i==j) for i in range(len(types))]+[-z])
    for j in range(s//2+1):
        for q in range(4):
            if j==0 and q==0:continue
            rows.append(vec(lambda w,h:(-1)**((q%2)*h+(q//2)*(w//2))*kr(s,w,j))+[-comb(s,j)])
    a=SMALL[m,s]
    assert a and all(0<=i<len(rows) and x>0 for i,x in a)
    assert all(len(t)==len(types)+1 for t in rows)
    total=[sum(x*rows[i][k] for i,x in a) for k in range(len(types)+1)]
    assert max(total[:-1])<=0<total[-1],(m,s,total)
    return total[-1]


SMALL={
    (18,15):[(2, 1), (4, 10), (7, 5), (10, 3)],
    (18,16):[(2, 2), (4, 32), (7, 8), (9, 8), (10, 5)],
    (18,17):[(2, 1), (4, 16), (5, 18), (6, 2), (7, 8)],
    (18,18):[(2, 1), (4, 16), (5, 18), (6, 2), (7, 8)],
    (19,16):[(2, 2), (9, 5), (13, 2)],
    (19,17):[(2, 14), (9, 24), (13, 17)],
    (19,18):[(2, 7), (13, 10)],
    (19,19):[(2, 126), (13, 151), (17, 11)],
    (20,17):[(2, 10), (10, 56), (14, 17)],
    (20,18):[(2, 14), (5, 576), (7, 126), (10, 7), (14, 18), (15, 18)],
    (20,19):[(2, 126), (5, 2240), (6, 2240), (14, 151), (18, 11)],
    (20,20):[(1, 30), (2, 4), (5, 16), (6, 16), (14, 1)],
    (21,18):[(2, 136), (12, 572), (14, 180), (18, 144), (22, 99)],
    (21,19):[(0, 21), (3, 2), (7, 24), (8, 24), (16, 1)],
    (21,20):[(2, 26), (4, 320), (8, 960), (11, 40), (12, 13), (16, 70), (18, 60), (19, 20)],
    (21,21):[(1, 560), (2, 64), (4, 320), (6, 128), (8, 448), (16, 8), (18, 16), (19, 15), (23, 1)],
    (22,19):[(2, 590), (11, 2955), (13, 304), (15, 1140), (19, 399), (23, 95)],
    (22,20):[(0, 2), (6, 48), (10, 2), (15, 1), (18, 1)],
    (22,21):[(1, 830), (2, 90), (4, 416), (6, 1056), (10, 220), (15, 7), (18, 28), (20, 6)],
    (22,22):[(1, 10), (2, 1), (4, 4), (5, 4), (6, 4), (7, 4), (8, 1), (10, 1)],
    (23,20):[(2, 8502), (12, 32923), (20, 4096), (24, 1052), (26, 3072), (40, 28)],
    (23,21):[(1, 630), (2, 70), (5, 896), (7, 960), (8, 3520), (15, 80), (16, 21), (17, 1), (18, 14), (19, 24), (21, 15)],
    (23,22):[(1, 273), (2, 28), (5, 336), (7, 320), (8, 576), (15, 14), (16, 7), (19, 8), (21, 5)],
    (23,23):[(1, 424), (2, 40), (5, 80), (7, 384), (8, 444), (9, 15), (15, 5), (16, 9), (22, 3)],
    (24,21):[(2, 116493468), (23, 16371432), (27, 9254532), (31, 10816064), (41, 544297), (45, 20091), (47, 2590446)],
    (24,22):[(0, 112341), (6, 109696), (12, 5999), (13, 55228), (18, 2571), (22, 857), (25, 2388), (27, 3817), (31, 2434)],
    (24,23):[(1, 69288), (2, 6962), (5, 50944), (6, 98432), (7, 68224), (8, 428672), (12, 2662), (17, 1751), (18, 920), (24, 678), (25, 91)],
    (24,24):[(1, 392), (2, 36), (6, 320), (7, 320), (8, 832), (9, 832), (11, 20), (17, 5), (23, 2)],
}

THREE={
    9: (5,()),
    10: (5,()),
    11: (5,[(5, 153), (10, 77), (14, 63), (17, 21), (19, 15), (55, 1960), (56, 504), (57, 504)]), # 730
    12: (6,[(6, 106), (12, 74), (17, 60), (21, 36), (24, 21), (26, 9), (67, 2016), (68, 2016)]), # 813
    13: (5,[(5, 90), (10, 56), (14, 48), (17, 21), (19, 15), (55, 1008), (56, 1008)]), # 472
    14: (5,[(1, 4753130), (2, 2502330), (4, 82800), (5, 231600286), (7, 2977606), (8, 1404798), (9, 23460), (10, 135746962), (12, 950626), (13, 467346), (14, 105653055), (16, 4029), (17, 43030860), (18, 24840), (19, 29337690), (55, 4673362560), (56, 1426293792), (57, 1224002880)]), # 748
    15: (5,[(0, 1653132), (1, 183720), (2, 11216605), (3, 771135), (5, 228678248), (7, 1802136), (8, 5122365), (9, 595575), (10, 172582010), (13, 1523560), (14, 138437012), (16, 97374), (17, 79097709), (18, 748578), (19, 48789875), (55, 6943632960), (56, 8982301440), (57, 632456160)]), # 844
    16: (5,[(5, 19), (10, 16), (14, 14), (17, 8), (19, 5), (55, 480), (56, 480)]), # 350
    17: (5,[(0, 168690), (1, 1987024), (2, 634150), (3, 214478), (5, 9938060), (7, 1131955), (8, 248333), (9, 73156), (10, 5730124), (12, 481921), (13, 95879), (14, 3203250), (16, 176402), (17, 706902), (18, 52700), (55, 115790720), (56, 60473920), (57, 18627520)]), # 947
}

def run():
    a=[check(3,(24-i,i),THREE[i]) for i in range(9,18)]
    assert list(map(ceil,a))==[0,0,730,813,472,748,844,350,947]
    print("p=3 complete",list(map(ceil,a)))
    cases=[shortened(m,s) for m in range(18,25) for s in range(m-3,m+1)]
    assert len(cases)==28 and len(SMALL)==28
    print("p=3 shortened",len(cases),"strict contradictions")
    z=triples()
    assert len(z)==109
    u={n:check(7,n,CERT.get(n,(4,()))) for n in z}
    assert set(CERT)=={n for n,w in u.items() if w} and len(CERT)==80
    assert max(u.values())==R(101701477,99686)
    print("p=7",len(z),"profiles, max",max(u.values()))
    print("Second finite calculation passed")

if __name__=="__main__":
    run()
