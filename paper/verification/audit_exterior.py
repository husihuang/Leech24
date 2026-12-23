"""Dual reconstruction of the first six outer shells and sharp simplex test.
No imports from other proof programs. Only exact integer or rational arithmetic.
See Appendices C, D and F of the English manuscript.
"""
from collections import Counter
from fractions import Fraction as R
from itertools import combinations_with_replacement, product
from math import comb, isqrt
from pathlib import Path
import json
import re

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
DEPTH = 6
I = range(24)


def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))


def lin(a,v,b,w):
    return tuple(a*x+b*y for x,y in zip(v,w))


def data():
    D = (HERE.parent/'appendix-d.tex').read_text(encoding='utf-8')
    assert 'f(X)=1+X+X^5+X^6+X^7+X^9+X^{11}' in D
    X = {int(n):tuple(map(int,re.findall(r'-?\d+',v)))
         for n,v in re.findall(r'X_\{?(7|9|25)\}?=\{\}&\(([^()]*)\)',D)}
    vertices = json.loads((HERE/'hole_witness.json').read_text(encoding='utf-8'))
    assert sorted(X)==[7,9,25] and set(vertices)=={'7','9','25'}
    return X,vertices


def allowed(v):
    # v is a candidate in sqrt(8) Lambda. Polynomial division decides
    # the first 23 binary digits, with parity extension in coordinate 23.
    if len(v)!=24 or any(not isinstance(x,int) for x in v):return False
    b = v[0]%2
    if any(x%2!=b for x in v):return False
    c = tuple((x-b)//2%2 for x in v)
    if sum(c)%2 or sum((x-b-2*y)//4 for x,y in zip(v,c))%2!=b:return False
    w = sum(c[i]<<i for i in range(23))
    f = 1+2+32+64+128+512+2048
    while w.bit_length()>11:
        w ^= f<<(w.bit_length()-12)
    return w==0


def words():
    # Reconstruct the code by division of all 12-bit leading blocks.
    out = []
    for t in range(4096):
        u = v = t<<11
        while v.bit_length()>11:
            v ^= 0b101011100011 << (v.bit_length()-12)
        z = u^v
        a = tuple((z>>i)&1 for i in range(23))+(z.bit_count()%2,)
        assert allowed(tuple(2*x for x in a))
        out.append(a)
    assert len(set(out))==4096
    assert Counter(map(sum,out))=={0:1,8:759,12:2576,16:759,24:1}
    return out


def coordinate_series(n,C,code):
    # Direct truncated theta series at a translated point, including the
    # parity of the integer translate. C=4X, points are n*(4z+2a+b)-C.
    limit = 16*n*(n+DEPTH)
    radius = isqrt(limit)
    table={}
    for i,a,b in product(I,(0,1),(0,1)):
        # enumerate integer y directly by congruence
        r = n*(2*a+b)-C[i]
        ys=range(-radius+((r+radius)%(4*n)), radius+1,4*n)
        choices = [(y*y,((y-r)//(4*n))%2) for y in ys]
        s0=min(s for s,t in choices)
        table[i,a,b] = (s0,tuple((s-s0,t) for s,t in choices))
    out=Counter()
    for a,b in product(code,(0,1)):
        P=[table[i,a[i],b] for i in I]
        base=sum(s for s,t in P)
        if base>limit:continue
        d={(base,b):1}
        for _,items in P:
            dd=Counter()
            for (s,t),c in d.items():
                for x,h in items:
                    if s+x<=limit:dd[s+x,t^h]+=c
            d=dd
        for (s,t),c in d.items():
            if t:continue
            k,r=divmod(s-16*n*n,16*n)
            assert r==0 and 0<=k<=DEPTH
            out[k]+=c
    return [out[k] for k in range(DEPTH+1)]


def cycles(n,C,verts):
    assert len(C)==24 and allowed(C)
    r=24//(n-1)
    assert len(verts)==r and all(len(a)==n for a in verts)
    assert all(allowed(v) for a in verts for v in a)
    Y=[[lin(n,v,-1,C) for v in a] for a in verts]  # n sqrt(8) y
    for j,l,i,h in product(range(r),range(r),range(n),range(n)):
        gij=2*(i==h)-((i-h)%n in (1,n-1))
        assert dot(Y[j][i],Y[l][h])==8*n*n*gij*(j==l)
    assert all(all(sum(row)==0 for row in zip(*a)) for a in Y)
    # g/(12n) is the first row of the inverse on mean-zero vectors.
    g=[n*n-1-6*i*(n-i) for i in range(n)]
    assert sum(g)==0
    for i in range(n):
        assert 2*g[i]-g[i-1]-g[(i+1)%n]==12*(n*(i==0)-1)
    den=12*n*n
    base=tuple((den//n)*i for i in C)  # den sqrt(8) c
    Z=[[tuple(-sum(g[(i-h)%n]*v for h,v in enumerate(row))
              for row in zip(*a)) for i in range(n)] for a in Y]
    def integral(v):
        return all(x%den==0 for x in v) and allowed(tuple(x//den for x in v))
    for j in range(r):
        for i,h in product(range(n),repeat=2):
            z=Z[j][i]
            assert dot(z,Y[j][h])==8*den*(1-n*(i==h))
            assert dot(z,Z[j][h])*12*n==8*den*den*g[(i-h)%n]
        delta=lin(1,Z[j][1],-1,Z[j][0])
        assert integral(tuple(n*x for x in delta))
        for i,z in enumerate(Z[j]):
            rem=lin(1,z,-1,Z[j][0])
            rem=lin(1,rem,-i,delta)
            assert integral(lin(1,rem,comb(i,2),base))
    return Y,base,den,Z,integral


def circle_table(n,k,target):
    # m_j is a multiset of k positions. Its contribution to the energy
    # is sum_{s<t} (i_t-i_s)*(n-i_t+i_s) for sorted positions.
    tab=[Counter() for _ in range(n)]
    total=0
    for v in combinations_with_replacement(range(n),k):
        total+=1
        a=sum(v)
        ss=sum(x*x for x in v)
        e=n*sum((2*t+1-k)*x for t,x in enumerate(v))-k*ss+a*a
        assert e>=0
        if k<=3:assert e==sum((x-y)*(n-x+y) for t,x in enumerate(v) for y in v[:t])
        if e<=target:tab[a%n][e,(ss-a)//2%n]+=1
    assert total==comb(n+k-1,k)
    return tab


def defect_series(n,base,den,Z,integral):
    r=len(Z)
    j0=tuple(sum(v) for v in zip(*(row[0] for row in Z)))
    steps=[lin(1,v[1],-1,v[0]) for v in Z]
    sols=[r*n]
    first=[]
    for k in range(1,DEPTH+1):
        target=2*((n+1)*k*k-n-k)
        tab=circle_table(n,k,target)
        count=0
        # Energy depends on pairwise separations. The residue class of
        # the reconstructed vector depends only on the following r+1 sums.
        for a in product(range(n),repeat=r):
            v=tuple(k*x+sum(t*h for t,h in zip(a,row)) for x,row in zip(j0,zip(*steps)))
            bs=[b for b in range(n) if integral(lin(1,v,1-b,base))]
            if not bs:continue
            ways={(0,0):1}
            for z in a:
                d=Counter()
                for (x,y),c in ways.items():
                    for (e,t),mult in tab[z].items():
                        if x+e<=target:d[x+e,(y+t)%n]+=c*mult
                ways=d
            add=sum(ways.get((target,b),0) for b in bs)
            count+=add
            if k==1 and add:
                assert add==1
                X=tuple(sum(t) for t in zip(*(row[i] for row,i in zip(Z,a))))
                assert integral(lin(1,X,1,base))
                assert dot(X,X)*n==8*den**2*(2*n+2)
                point=tuple((x+y)//den for x,y in zip(X,base))
                first.append((a,X,point))
        sols.append(count)
    assert len(first)==sols[1] and len({p for a,x,p in first})==sols[1]
    return sols, first



def matvec(A,x):
    return tuple(dot(z,x) for z in A)


def solve(A,b):
    # Solve over Q with exact elimination. Used only for the adversarial
    # experiment, independently of the explicit inverse on the circle.
    a=[list(map(R,row)) + [R(y)] for row,y in zip(A,b)]
    for i in I:
        j=next(t for t in range(i,24) if a[t][i])
        a[i],a[j]=a[j],a[i]
        a[i]=[u/a[i][i] for u in a[i]]
        for j in I:
            if i!=j and a[j][i]:a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
    x=tuple(v[-1] for v in a)
    assert matvec(A,x)==tuple(b)
    return x


def adversarial(n,Y,base,den,outer):
    assert len(outer)=={7:49,9:27,25:5}[n]
    S=8*n*n
    indices,X,point=outer[0]
    assert indices=={7:(0,0,2,0),9:(0,1,1),25:(2,)}[n]
    assert all(z*n%den==0 for z in X)
    x=tuple(z*n//den for z in X)                    # scaled by n sqrt(8)
    for j,row in enumerate(Y):
        assert [R(dot(x,v),S) for v in row]==[R(1,n)-(i==indices[j]) for i in range(n)]
    if n in (7,9):
        # Remove just w>=0. Q=I+(3/220)(I-2 e_3 e_3^t) with 1-based e_3.
        q=tuple(R(217 if t==2 else 223,220) for t in I)
        mu=(sum(q)-24)/24
        h=(1-min(q))/mu
        assert mu==R(1,80) and h==R(12,11)
        assert q[0]**23*q[2]<R(400,289)
        assert min(q)*6>4
        # A coordinate of a norm-four vector (in sqrt(8) units) is at
        # most 4. Odd 5 would already cost 25+23 and even 6 costs 36.
        assert all(a<=4 for a in range(isqrt(32)+1) if a*a+23*(a%2)<=32)
        assert 2*(q[0]+q[2])==4
        assert allowed(tuple(4*int(i in (0,2)) for i in I))
        alpha=R(7,4)
        def green(d):return R(n*n-1-6*d*(n-d),12*n)
        w=[[-alpha*n*green((i-t)%n) for i in range(n)] for t in indices]
        assert all(sum(a)==0 and min(a)<0 for a in w)
        b=tuple(mu*sum(w[j][i]*v[t] for j,row in enumerate(Y)
                       for i,v in enumerate(row))/2 for t in I)
        assert b==tuple(mu*alpha*n*z/2 for z in x)
        def dist(z):return sum(q[t]*(z[t]-b[t]/q[t])**2 for t in I)/S
        slack=[]
        for j,row in enumerate(Y):
            for i,v in enumerate(row):
                d=sum((q[t]-1)*v[t]**2 for t in I)/S/mu
                gw=2*w[j][i]-w[j][i-1]-w[j][(i+1)%n]
                assert gw==alpha*(1-n*(indices[j]==i))
                assert d>gw and dist(v)>2 and d>0
                slack.append(d-gw)
        L=2*(1/mu-(n+1)*h)/n
        cost=sum(-min(a) for a in w)
        assert cost==alpha*2*(n+1) and cost>L>0 and dist(x)<2
        assert dist(x)=={7:R(120878065593,61048537088),9:R(15407505103,8409747456)}[n]
        print("Signed relaxation fails. Nearest slack, outer distance squared, true cost, L",
              min(slack),dist(x),cost,L)
        return

    assert sum(v!=0 for v in point)==16 and sum(v<0 for v in point)==8
    assert point==(2,2,2,0,2,-2,-2,0,-2,-2,-2,0,0,0,2,2,2,2,0,0,0,-2,-2,-2)
    # From here n=25. The following matrices act in the ORIGINAL Euclidean
    # coordinates, not on the 25 formal variables.
    g=[R(52,25)-R(i*(25-i),50) for i in range(25)]
    T2=sum(z*(4*z+2*g[i-1]) for i,z in enumerate(g))
    assert T2==R(16276,125) and sum(map(abs,g))==R(504,25)
    value=g[0]**2+R(6,n)+T2-2*R(n-1,n*n)+2*g[0]*R(n-2,n)-R(2,n)**2/24
    assert value==R(519467,3750)
    assert (6*sum(map(abs,g))-1) * (2+R(4,n))/4 < R(81,10)**2
    assert R(81,10)+(R(2)+R(4,n)+R(1,2))/2 < 10
    assert 100<value and 147**2<value*n*n/4<148**2
    row=Y[0]
    for ix,xx,p in outer:
        assert all(z*n%den==0 for z in xx)
        x=tuple(z*n//den for z in xx)
        # The exact norm of the linear functional is the same for all five.
        C=[[R(x[i]*x[j],S)+sum((g[(ix[0]-t)%n]-R(1,n))*z[i]*z[j]
                 for t,z in enumerate(row))/S-(i==j)*R(2,24*n) for i in I] for j in I]
        assert sum(C[i][i] for i in I)==0 and sum(dot(r,r) for r in C)==value
        if ix!=indices:continue
        for scale in (R(9999,10000),R(1),R(10001,10000)):
            A=[[-scale*R(300,519467)*t for t in r] for r in C]
            u2=sum(dot(r,r) for r in A)
            assert u2==scale**2*R(24,519467)<R(1,147)**2
            Q=[[A[i][j]+int(i==j) for i in I] for j in I]
            def norm(v):return dot(v,matvec(Q,v))
            # Reconstruct the circumcenter by solving the 24 actual
            # equidistance equations and then applying Q^{-1}.
            p0=row[0]
            u=solve([lin(2,v,-2,p0) for v in row[1:]],
                    [norm(v)-norm(p0) for v in row[1:]])
            shift=solve(Q,u)
            def dist(v):return norm(lin(1,v,-1,shift))/S
            radius2=dist(p0)
            assert all(dist(y)==radius2 for y in row)
            gap=dist(x)-radius2
            assert gap==R(2,25)*(1-scale)
            print('Simplex scale, outer minus circumradius squared',scale,gap)
    print('Uniform simplex threshold squared',R(24,519467))


def main():
    X,V=data()
    code=words()
    for n in (7,9,25):
        C=tuple(4*v for v in X[n])
        Y,base,den,Z,integral=cycles(n,C,V[str(n)])
        t=coordinate_series(n,C,code)
        s,outer=defect_series(n,base,den,Z,integral)
        print("n",n,"coordinate theta",t,"cycle defects",s)
        assert t==s
        print("First outsider",outer[0][0],outer[0][2])
        adversarial(n, Y, base, den, outer)

if __name__=='__main__':main()
