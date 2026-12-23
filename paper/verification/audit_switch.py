"""Directed checks for the quartet lemma and actual boundary lattices.
The witnesses test local assumptions only.  They have large covering radius.
"""
from itertools import combinations,permutations,product
from fractions import Fraction as Q
from math import comb,prod
from collections import Counter
from pathlib import Path
import sys

if not __debug__:raise SystemExit("Keep assertions enabled")
axes=tuple(range(4))
pairs=tuple(combinations(axes,2))
triples=tuple(combinations(axes,3))
signs=tuple(product((1,-1),repeat=4))

def line(v):
    k=next(t for t in v if t)
    return tuple(v) if k>0 else tuple(-x for x in v)

def base():
    return frozenset(tuple(2*int(i==j) for j in axes) for i in axes)

families=[base()]+[frozenset(line(v) for v in signs if prod(v)==s) for s in (1,-1)]

def switch():
    assert len(set.union(*(set(z) for z in families)))==12
    images=0
    for k,b in enumerate(families):
        assert len(b)==4
        assert all(sum(a*c for a,c in zip(u,v))==4*int(u==v) for u in b for v in b)
        for row in permutations(b):
            for d in signs:
                out=[]
                for s in (1,-1):
                    t=set()
                    for r in signs:
                        if prod(r)!=s or r[0]<0:continue
                        q=[sum(row[i][j]*r[i]*d[i] for i in axes) for j in axes]
                        assert all(x%2==0 for x in q)
                        t.add(line([x//2 for x in q]))
                    out.append(frozenset(t))
                    images+=1
                assert set(out)==set(families)-{b}
    assert images==2304
    print('All ordered and signed presentations',images//2,'images',images)

# Affine forms with independent coordinates for s, the t_i, the U_i and V_ij.
class Lin(tuple):
    n=16
    def __new__(cls,x):
        if isinstance(x,(int,Q)):return tuple.__new__(cls,[Q(x)]+[Q(0)]*15)
        u=tuple(x)
        assert len(u)==cls.n
        return tuple.__new__(cls,u)
    def __neg__(self):return Lin(-a for a in self)
    def __add__(self,b):return Lin(a+c for a,c in zip(self,Lin(b)))
    __radd__=__add__
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,s):return Lin(a*s for a in self)
    __rmul__=__mul__
    def __truediv__(self,t):return self*Q(1,t)
def unit(i):return Lin(Q(int(i==k)) for k in range(16))

def implications():
    s=unit(1)
    t=[unit(2+i) for i in axes]
    U=[unit(6+i) for i in axes]
    V={e:unit(10+j) for j,e in enumerate(pairs)}
    T=sum(t)
    equal=opposite=0
    choices=[]
    for tri in triples:
        P=sum(t[i] for i in tri)-s
        edges=tuple(combinations(tri,2))
        def neg(v):
            return -P-4-sum(v[i]*U[i] for i in tri)-sum(v[i]*v[j]*V[i,j] for i,j in edges)
        def signmaps(r):
            return [dict(zip(tri,u)) for u in product((1,-1),repeat=3) if prod(u)==r]
        block=[]
        for a,b in product(signmaps(1),signmaps(-1)):
            F=(neg(a)+neg(b))/2
            diff=[i for i in tri if a[i]!=b[i]]
            if len(diff)==1:
                i=diff[0]
                j,k=sorted(set(tri)-{i})
                add=t[j]-s+a[j]*U[j]+t[k]-s+a[k]*U[k]+t[j]+t[k]+a[j]*a[k]*V[j,k]
                assert F+add+2*(t[i]-1)==P-6
                equal+=1
            else:
                assert len(diff)==3
                B={(j,k):-a[j]*a[k]*V[j,k] for j,k in edges}
                assert F==sum(B.values())-P-4
                for e in edges:
                    i,=set(tri)-set(e)
                    assert F+sum(t[j]+t[k]-B[j,k] for j,k in edges if (j,k)!=e)==B[e]-4+s+t[i]
                block.append({e:-a[e[0]]*a[e[1]] for e in edges})
                opposite+=1
        choices.append(block)
    assert (equal,opposite)==(48,16)
    # A shared edge has two lower bounds whose sum is strictly positive.
    for j,k in pairs:
        i,l=sorted(set(axes)-{j,k})
        assert (4-s-t[i])+(4-s-t[l])==(8-T)+(t[j]-s)+(t[k]-s)
    good=0
    for group in product(*choices):
        labels={e:{b[e] for b in group if e in b} for e in pairs}
        if any(len(q)>1 for q in labels.values()):continue
        ways=[r for r in signs if r[0]>0 and all(
              -r[i]*r[j] in labels[i,j] for i,j in pairs)]
        assert len(ways)==1
        good+=1
    assert good==8
    # After the common orientation V_ij=-B_ij, all statements below
    # are checked as identities of coefficients, not just at sample points.
    B={e:-w for e,w in V.items()}
    res=[sum(B[e] for e in combinations(tri,2))-sum(t[i] for i in tri)+s-4 for tri in triples]
    r=(sum(B.values())-T)/4
    assert 8*(r-2)==sum(res)+sum(z-s for z in t)
    D={(j,k):t[j]+t[k]-B[j,k] for j,k in pairs}
    assert sum(D.values())==2*T-4*r
    for i in axes:
        m=[1-2*int(i==k) for k in axes]
        u=(T+sum(m[j]*m[k]*V[j,k] for j,k in pairs))/4
        a=sum(v for e,v in D.items() if i not in e)
        assert 4*(u+1)==4*(t[i]-1)+2*(8-T)+4*(r-2)+2*a
    print('Single mismatch, opposite signs, compatible triangles',equal,opposite,good)

def constraints():
    # Recover the actual extreme points by intersecting the planes that
    # cut the (d,u,v) prism. Test all c rows, including zero coordinates.
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    import review_fourier as src
    _,dens,_,_,_,rows=src.load_tables()
    prices=[y[91:97] for g,r,y in dens]+[y[91:97] for G,y,g,f,s in rows if g]
    # Coordinates d>=1,u>=0,u+d<=2,0<=v<=3, v=u/3,u,3u.
    planes=[(1,0,0,1),(0,1,0,0),(1,1,0,2),(0,0,1,0),(0,0,1,3)]
    planes.extend((0,k,k-4,0) for k in (1,2,3))
    points=set()
    for triple in combinations(planes,3):
        a=[list(map(Q,r)) for r in triple]
        for i in range(3):
            pick=next((j for j in range(i,3) if a[j][i]),None)
            if pick is None:break
            a[i],a[pick]=a[pick],a[i]
            a[i]=[x/a[i][i] for x in a[i]]
            for j in range(3):
                if i!=j:a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
        else:
            d,u,v=(r[3] for r in a)
            if d>=1 and u>=0 and d+u<=2 and 0<=v<=3:points.add((d,u,v))
    assert points=={(d,u,v) for d,u in [(1,0),(1,1),(2,0)] for v in (0,Q(u,3),u,3*u,3)}
    tested=0
    for n in range(25):
        z=24-n
        assert sum(comb(n,k)*comb(z,4-k) for k in range(5))==comb(24,4)
        for d,u,v in points:
            val=comb(n,4)
            for k in range(1,4):
                val+=comb(n,k)*comb(z,4-k)*max(0,(k*u-(4-k)*v)/k)
            local=(n,n*u,72+n*u-z*v,1,2-d,-val)
            for c in prices:
                assert len(c)==6 and c[2]<=0 and c[5]<=0
                assert sum(a*b for a,b in zip(c,local))>=0
                tested+=1
    h=lambda t:1-23*t*t/(1+2*t)
    assert 25*h(Q('.06'))+h(-Q('.06'))>24
    assert 2*comb(24,3)==4048
    print('Distinct price rows (with multiplicity), vertices, tests',len(prices),len(points),tested)

# Coordinates for D4* are doubled.  parities V and C are the two
# independent labels in D4*/D4.  Their sum is the even half-sum S.
def label(q):
    assert len(q)==4 and len({z%2 for z in q})==1
    a=sum(q)//2%2
    b=q[0]%2
    return (a^b,b)  # V=(1,0), C=(0,1), S=(1,1)

def examples(block):
    sig=Q(1,100)
    # block=0 tests the strict endpoint. block=1 realizes two inverses.
    nm=3-block
    mult=2-block
    def glue(a):
        return (a[0]^a[-1],a[1]^a[-1]) if nm==3 else a
    def offset(q):
        return 2*sum(z*z for z in q)//4-block*sum(q)**2//4
    def cost(q,m):
        t=sum(z*z for z in m)
        return Q(sum(z*z for z in q),4)+t+sig*(offset(q)-mult*t)
    assert 6*(1-2*sig)>4*(1+sig) and 5*(1-2*sig)>4*(1+sig)
    bins=Counter()
    # All vectors of squared norm at most four in the standard metric.
    for v in product(range(-2,3),repeat=nm):
        s=sum(a*a for a in v)
        if s>4:continue
        par=glue(tuple(a%2 for a in v))
        for q in product(range(-4+par[1],5,2),repeat=4):
            if sum(z*z for z in q)>4*(4-s) or label(q)!=par:continue
            w=cost(q,v)
            if not w:continue
            assert w>=2 and abs(w-4)>=4*sig
            bins[w]+=1
    assert min(bins)==2
    assert (24-4-nm)*Q(9,4)>1 # obstruct global covering
    # Deviation in units of sigma for a vector with D4* block only.
    units=[]
    for fam in families:
        assert len({label(q) for q in fam})==1
        a=label(next(iter(fam)))
        z=sorted(offset(q) for q in fam)
        if block==0 or min(z)>0:
            # Confirm a negative representative in the actual input
            # class by testing that the difference belongs to the lattice.
            choices=[i for i in range(nm) if glue(tuple(int(i==j) for j in range(nm)))==a]
            assert len(choices)==1
            for q in fam:
                v=tuple(-int(j==choices[0]) for j in range(nm))
                assert label(q)==glue(tuple(x%2 for x in v)) and cost(q,v)>=2
            z0=cost((0,)*4,tuple(int(i==choices[0]) for i in range(nm)))
            assert z0==1-mult*sig
        units.append(z)
    assert units==([ [2]*4 ]*3 if not block else [[1]*4,[-2,2,2,2],[1]*4])
    print('Local D4 extension',nm,'nearby counts',sum(bins.values()),'oriented families',units)

def small_triangle():
    # (a,b,c) pairwise perpendicular, squared length 16/3.
    # The lattice is generated by them and (a+b+c)/2.
    assert Q(16,3)*3/4==4
    assert all(Q(16,3)*sum(u*u for u in v)==16 for v in product((-1,1),repeat=3))
    print('The endpoint 16/3 allows three labels with no real signed relation')

if __name__=='__main__':
    switch()
    implications()
    constraints()
    examples(0)
    examples(1)
    small_triangle()
