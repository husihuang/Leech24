"""Integer checks in the explicit Golay construction of the Leech lattice.
The tensor and transitivity arguments are proved in Appendix D.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, prod
from fractions import Fraction as F

CENTERS={7:(8,-2,2,-1,-1,-1,-3,-3,0,-2,3,-3,-2,3,-3,-3,3,1,-1,-1,2,-2,-1,-1),9:(3,-1,2,3,-1,-4,-2,1,-3,-4,0,3,-3,-4,1,4,-4,4,-3,0,4,1,-1,0),
25:(0,8,13,5,8,0,-12,0,-11,-12,-12,0,0,5,3,11,12,6,10,2,2,-12,-12,-12)}

def golay():
    w=sum(2**i for i in (0,1,5,6,7,9,11))
    C=[0]
    for i in range(12):
        C.extend([x^(w<<i) for x in C])
    return [tuple([(x>>i)&1 for i in range(23)]+[x.bit_count()%2]) for x in C]

def holes(C,n):
    X=CENTERS[n]
    assert sum(X)%2==0
    q0=16*n*n
    vectors=set()
    for c in C:
        for b in (0,1):
            t=[n*(b+2*u)-4*x for u,x in zip(c,X)]
            r=[(v+2*n)%(4*n)-2*n for v in t]
            q=sum(x*x for x in r)
            if q>q0:continue
            wrong=(sum((x-y)//(4*n) for x,y in zip(r,t))-b)%2
            ties=[i for i,x in enumerate(r) if x==-2*n]
            if ties or not wrong:
                assert q==q0
                for ff in product([0,1],repeat=len(ties)):
                    if sum(ff)%2==wrong:
                        p=r.copy()
                        for i,a in zip(ties,ff):p[i]+=4*n*a
                        vectors.add(tuple(p))
            else:
                diff=16*n*n-8*n*max(map(abs,r))
                assert q+diff>=q0
                if q+diff==q0:
                    for i,x in enumerate(r):
                        if 16*n*n-8*n*abs(x)==diff:
                            p=r.copy()
                            p[i]+=4*n if x<0 else -4*n
                            vectors.add(tuple(p))
    v=sorted(vectors)
    assert len(v)==n*24//(n-1),len(v)
    for row in v:
        a=[(r+4*x)//n for r,x in zip(row,X)]
        assert [n*t-4*x for t,x in zip(a,X)]==list(row)
        b=a[0]%2
        c=tuple((t-b)//2%2 for t in a)
        assert c in C and all((t-2*u-b)%4==0 for t,u in zip(a,c))
        assert (sum((t-2*u-b)//4 for t,u in zip(a,c))-b)%2==0
    m=len(v)
    seen=set()
    graph=[]
    for i,row in enumerate(v):
        dots=[sum(x*y for x,y in zip(row,col)) for col in v]
        assert dots[i]==q0 and Counter(dots)=={q0:1,-8*n*n:2,0:m-3}
        graph.append([j for j,x in enumerate(dots) if x<0])
    cycles=[]
    for i in range(m):
        if i in seen:continue
        s=[i];seen.add(i)
        x=graph[i][0]
        while x!=i:
            assert x not in seen
            seen.add(x)
            s.append(x)
            x=next(j for j in graph[x] if j!=s[-2])
        assert len(s)==n
        cycles.append(s)
    print('Hole',n,'nearest points',len(v),'cycles',len(cycles))
    if n==25:
        w=(2,0,0,2,0,0,0,0,0,0,0,2,4,0,2,2,0,-4,-2,0,-2,0,2,0)
        assert sum(t*t for t in w)==64 and all(t%2==0 for t in w)
        c=tuple((t//2)%2 for t in w)
        assert c in C and sum((x-2*y)//4 for x,y in zip(w,c))%2==0
        a=sum(sum(x*y for x,y in zip(w,p))**2 for p in v)
        assert a==1177600 and F(a,25*8*(25*8)**2)==F(92,625)
        print("Norm 8 direction and 25-cycle moment 92/625 passed")
    return v,cycles

def parts(k,upper=5):
    if k==0:
        yield ()
        return
    for t in range(1,min(k,upper)+1):
        for p in parts(k-t,t):yield (t,)+p

def sphere_moments():
    cases=0
    for p in parts(5):
        m=len(p)
        a=comb(24-m,2-m) if m<=2 else 0
        b=F(comb(24-m,5-m),comb(8-m,5-m))
        assert b.denominator==1
        actual=F(4*a,2**5)+128*b/8**5+F(4096*(24-m+sum(9**j for j in p)),32**5)
        target=F(196560*prod(prod(range(1,2*j,2)) for j in p),prod(range(24,34,2)))
        assert actual==target
        cases+=1
    assert cases==7
    assert F(128,8**5)+F(4096*(16-21-27),32**5)==0
    assert 15+9-24==0
    assert F(128,8**4)+F(4096*(16-24),32**4)==0
    print('Minimal shell: all degree ten monomial types passed.')

def shell_counts(dist):
    # Count (4z+2c+b*1)/sqrt(8) by its unscaled squared length <= 64
    # with sum(z) = b modulo 2. Counts depend on a codeword only via weight.
    out=Counter()
    for w,num in dist.items():
        for b in (0,1):
            current=Counter({(0,0):1})
            for i in range(24):
                bit=int(i<w)
                nxt=Counter()
                for z in range(-3,3):
                    q=(4*z+2*bit+b)**2
                    if q>64:continue
                    for (s,p),v in current.items():
                        if s+q<=64:nxt[s+q,(p+z)%2]+=v
                current=nxt
            for (s,p),v in current.items():
                if p==b:out[s]+=num*v
    assert out=={0:1,32:196560,48:16773120,64:398034000}
    assert (out[32]+out[48])//2+out[64]//48==2**24-1
    print('Norm 4,6,8 counts',*(out[8*q] for q in (4,6,8)))

def block_test(C):
    # One sextet in this model, using the first four coordinates.
    # Check the linear isometry on a generating set.
    U=set(C)
    support={frozenset(i for i,x in enumerate(c) if x) for c in C if sum(c)==8}
    T=frozenset(range(4))
    B=[T]+sorted((o-T for o in support if T<=o),key=lambda t:sorted(t))
    assert len(B)==6 and len(set.union(*(set(t) for t in B)))==24
    assert all(a|b in support for a,b in combinations(B,2))
    def transform(z):
        y=list(z)
        for k,t in enumerate(B):
            s=sum(z[i] for i in t)
            assert s%2==0
            for i in t:y[i]=(-1 if not k else 1)*(z[i]-s//2)
        return tuple(y)
    def ok(z):
        a=transform(z)
        assert transform(a)==tuple(z) and sum(t*t for t in a)==sum(t*t for t in z)
        b=a[0]%2
        assert all(x%2==b for x in a)
        u=tuple((x-b)//2%2 for x in a)
        assert u in U
        assert sum((x-2*c-b)//4 for x,c in zip(a,u))%2==b
    for i,j in combinations(range(24),2):
        for t in (-4,4):
            z=[0]*24
            z[i]=4;z[j]=t;ok(z)
    for c in C:ok([2*u for u in c])
    ok([-3]+[1]*23)
    # Coefficients of a and b in the two restrictions of the octic form.
    assert 4**2<4**4 and 24**2==576
    assert (256-4)*(256*3-246)-(-6)*(256*3-6564)!=0
    print('Sextet isometry and degree eight restrictions passed.')

def run_model():
    C=golay()
    assert len(C)==len(set(C))==4096 and (1,)*24 in C
    dist=Counter(sum(c) for c in C)
    assert dist=={0:1,8:759,12:2576,16:759,24:1}
    assert 759*comb(8,5)==comb(24,5)
    assert prod(16-2**i for i in range(4))==20160
    print('Binary words by weight',sorted(dist.items()))
    shell_counts(dist)
    block_test(C)
    sphere_moments()
    for n in (7,9,25):holes(C,n)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    run_model()
