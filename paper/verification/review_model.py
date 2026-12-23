"""Check the model and the three Delaunay cells directly from the revised text."""
from fractions import Fraction as Q
from collections import Counter
from math import comb, prod, factorial
from itertools import combinations
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

def coordinates():
    a=(Path(__file__).resolve().parents[1]/"appendix-d.tex").read_text(encoding="utf-8")
    b=(Path(__file__).resolve().parents[1]/"appendix-f.tex").read_text(encoding="utf-8")
    def numbers(s):
        y=tuple(int(x) for x in re.findall(r"-?\d+",s))
        assert len(y)==24
        return y
    centers={int(n):numbers(v) for n,v in re.findall(r"X_\{?(7|9|25)\}?=\{\}&\(([^()]*)\)",a)}
    assert set(centers)=={7,9,25}
    v=b.split(r"\sqrt8\,w={}&(")[1].split(")")[0]
    return centers,numbers(v)

def bits(S):return sum(1<<j for j in S)

def code():
    C=set()
    for x in range(4096):
        y=0
        for j in (0,1,5,6,7,9,11):
            y^=x<<j
        y|=(y.bit_count()%2)<<23
        C.add(y)
    assert len(C)==4096
    assert Counter(x.bit_count() for x in C)=={0:1,8:759,12:2576,16:759,24:1}
    O=[x for x in C if x.bit_count()==8]
    # Reconstruct every sextet and every extension of a five-set.
    quadruples={}
    fives=Counter()
    for x in O:
        points=[i for i in range(24) if (x>>i)&1]
        for J in combinations(points,4):
            t=bits(J)
            quadruples.setdefault(t,[]).append(x^t)
        fives.update(bits(K) for K in combinations(points,5))
    assert len(fives)==comb(24,5) and set(fives.values())=={1}
    six={tuple(sorted([t]+v)) for t,v in quadruples.items()}
    assert len(six)*6==len(quadruples)==comb(24,4)
    for a in six:
        assert len(a)==6 and all((x&y)==0 and (x|y) in C for x,y in combinations(a,2))
    print('All five-set extensions, sextets',len(fives),len(six))
    return C

def shells(C):
    # Exponential generating functions for multiplicities of each
    # possible (squared coordinate, parity) pair. Y^2=1.
    def mult(bits,b,part):
        # Return polynomial evaluated at Y = +1 or -1 by exponentiation.
        def mul(a,d):
            y=Counter()
            for s,v in a.items():
                for t,w in d.items():
                    if s+t<=64:y[s+t]+=v*w
            return y
        out={0:1}
        for t,m in ((0,24-bits),(1,bits)):
            base=Counter()
            for y in range(-8,9):
                if (y-2*t-b)%4==0:
                    base[y*y]+=part**(((y-2*t-b)//4)%2)
            while m:
                if m%2:out=mul(out,base)
                m//=2
                base=mul(base,base)
        return out
    z=Counter()
    for k,w in Counter(x.bit_count() for x in C).items():
        for b in (0,1):
            A,B=mult(k,b,1),mult(k,b,-1)
            for j in range(65):
                u=A.get(j,0)+(-1)**b*B.get(j,0)
                assert u>=0 and u%2==0
                z[j]+=w*(u//2)
    assert {i:a for i,a in z.items() if a}=={0:1,32:196560,48:16773120,64:398034000}
    assert 1+Q(z[32]+z[48],2)+Q(z[64],48)==1<<24
    print('Lengths 4,6,8 and mod-2 count passed')
    return z[32]

def interpolation(c):
    assert c==2*comb(28,5)
    m=Q(45,64)
    den=prod(range(24,34,2))
    assert Q(120,den)*comb(28,5)==m
    def odd_fac(n):return prod(range(1,n+1,2))
    # Moment of (x.Y)^i (z.Y)^5 at unit x, Y uniform on the sphere.
    d=Counter()
    for i,w in [(1,Q(1,64)),(3,-Q(5,16)),(5,Q(1))]:
        for k in range(1,i+1,2):
            ways=comb(i,k)*comb(5,k)*factorial(k)*odd_fac(i-k-1)*odd_fac(4-k)
            d[k]+=w*ways/prod(range(24,24+i+5,2))
    assert d[1]==d[3]==0 and d[5]==Q(120,den)
    print('Degree five reproducing formula, coefficient',d[5])

def legal(c,C):
    if len(c)!=24 or sum(c)%8 not in (0,4):return False
    b=c[0]%2
    if any(x%2!=b for x in c):return False
    # In a doubly even code: sum(4z+2c+b*1) modulo 8 is 4 sum(z).
    return bits(i for i,x in enumerate(c) if (x-b)%4==2) in C and sum(c)%8==4*b

def hole(C,n,X,w):
    def dot(a,b):return sum(x*y for x,y in zip(a,b))
    assert legal(tuple(4*x for x in X),C)
    # Enumerate all coordinates in the ball through the first exterior layer.
    # The squared numerator bound is 16 n^2 + 16 n.
    cut=16*n*(n+1)
    def choices(k,c,b):
        # |n(4z+2c+b)-4X| <= 4sqrt(n(n+1)) < 5n.
        x=4*X[k]-n*(2*c+b)
        return tuple((4*n*z-x,z%2) for z in range((x-5*n)//(4*n),(x+5*n)//(4*n)+1)
                     if (4*n*z-x)**2<=cut)
    table={(j,c,b):choices(j,c,b) for j in range(24) for c in (0,1) for b in (0,1)}
    A={0:set(),1:set()}
    for tag in C:
        for b in (0,1):
            ch=[table[j,(tag>>j)&1,b] for j in range(24)]
            low=[0]*25
            for j in range(23,-1,-1):low[j]=low[j+1]+min(x*x for x,t in ch[j])
            def rec(j,z,s,p):
                if s+low[j]>cut:return
                if j==24:
                    if p==0:
                        k,r=divmod(s-16*n*n,16*n)
                        assert r==0 and k in A and z not in A[k]
                        a=tuple((v+4*x)//n for v,x in zip(z,X))
                        assert legal(a,C) and all(n*u-4*x==v for u,x,v in zip(a,X,z))
                        A[k].add(z)
                    return
                for y,t in ch[j]:
                    rec(j+1,z+(y,),s+y*y,p^t)
            rec(0,(),0,b)
    V=A[0]
    assert len(V)==n*24//(n-1)
    # Rebuild connected components from zero and negative inner products.
    adj={}
    for x in V:
        r={y:dot(x,y) for y in V}
        assert r[x]==16*n*n and set(r.values())=={16*n*n,0,-8*n*n}
        adj[x]={y for y,z in r.items() if z<0}
        assert len(adj[x])==2
    cycles=[]
    remaining=set(V)
    while remaining:
        group=set()
        todo={min(remaining)}
        while todo:
            x=todo.pop()
            if x in group:continue
            group.add(x)
            todo.update(adj[x]-group)
        assert len(group)==n and group<=remaining
        assert all(sum(v[i] for v in group)==0 for i in range(24))
        cycles.append(group)
        remaining-=group
    assert len(cycles)==24//(n-1)
    # At k=1, the nonnegative defects must have exactly one 1 per component.
    for x in A[1]:
        for g in cycles:
            assert sorted(8*n-dot(x,y) for y in g)==[0]*(n-1)+[8*n*n]
    if n==25:
        assert legal(w,C) and dot(w,w)==64
        score=sum(dot(x,w)**2 for x in V)
        assert score==1177600 and Q(score,25*8*(25*8)**2)==Q(92,625)
    print('n, nearest count, first exterior count',n,len(V),len(A[1]))
    return len(A[1])

def run():
    C=code()
    interpolation(shells(C))
    X,w=coordinates()
    for n in (7,9,25):hole(C,n,X[n],w)
    print('Coordinate model independently checked')

if __name__=='__main__':run()
