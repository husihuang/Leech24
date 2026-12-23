"""A coefficient check of the local angle identities and two geometric controls.
All graph polynomials below have 25 labeled vertices; no point sampling.
"""
from fractions import Fraction as Q
from math import comb
from itertools import combinations,permutations,product
from functools import cache
from pathlib import Path
import sys

if not __debug__:raise SystemExit("Keep assertions enabled")
sys.path.insert(0,str(Path(__file__).resolve().parent))

# The product of variables on labeled, unoriented edges is a multigraph.
# Renaming vertices does not change its permutation average.  Find a
# canonical form after *all* vertex relabelings using edge orders and flips.
def relabel(edges):
    names={}
    return tuple((c,names.setdefault(i,len(names)),names.setdefault(j,len(names)))
                 for c,i,j in edges)

@cache
def canonical(edges):
    if not edges:return ()
    assert len(edges)<=3
    colors=tuple(c for c,i,j in edges)
    ways=[]
    for order in permutations(edges):
        if tuple(x[0] for x in order)!=colors:continue
        for signs in product((0,1),repeat=len(order)):
            ways.append(relabel((c,j,i) if s else (c,i,j)
                                for s,(c,i,j) in zip(signs,order)))
    return min(ways)

def key(c,i,j):
    assert 0<=i<25 and 0<=j<25 and i!=j
    return (c,min(i,j),max(i,j))

class Graph:
    __slots__=('v',)
    def __init__(self,obj=0):
        if isinstance(obj,dict):
            self.v={k:v for k,v in obj.items() if v}
        elif isinstance(obj,(int,Q)):self.v={():Q(obj)} if obj else {}
        else:raise TypeError(type(obj))
    def __add__(self,b):
        v=self.v.copy()
        for k,c in asgraph(b).v.items():v[k]=v.get(k,0)+c
        return Graph(v)
    __radd__=__add__
    def __neg__(self):return Graph({k:-c for k,c in self.v.items()})
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if isinstance(b,(int,Q)):return Graph({k:c*b for k,c in self.v.items()})
        v={}
        for x,a in self.v.items():
            for y,z in b.v.items():
                k=tuple(sorted(x+y))
                v[k]=v.get(k,0)+a*z
        return Graph(v)
    __rmul__=__mul__
    def __truediv__(self,b):return self*Q(1,b)
    def __pow__(self,n):
        assert n in (2,3)
        return self*self if n==2 else self*self*self
    def mean(self):
        v={}
        for k,c in self.v.items():
            t=canonical(relabel(k))
            v[t]=v.get(t,0)+c
        return Graph(v)
    def zero(self):
        assert not self.v,list(self.v.items())[:3]

def asgraph(x):return x if isinstance(x,Graph) else Graph(x)
def total(xs):
    v={}
    for x in xs:
        for k,u in asgraph(x).v.items():v[k]=v.get(k,0)+u
    return Graph(v)
def mark(c,i,j):return Graph({(key(c,i,j),):Q(1)})
def d(i,j):return mark('delta',i,j)
def x(i,j):return d(i,j)+Q(1,24)
def y(i,j):return mark('y',i,j)
def h(i):return total(d(i,j) for j in V if i!=j)
V=range(25)
edges=tuple(combinations(V,2))
D=-total(h(i) for i in V)/25
H2=total(h(i)**2 for i in V)/25

def vertex():
    # A3 before averaging over the 25 vertices; y and the remainder of
    # the logarithm are independent symbols after using y=k*b-k*b*y.
    c=Q(24,25)
    k=Q(17,20)
    r=1/k
    I=range(1,25)
    def b(i,j):return c*d(i,j)
    def Y(j):return y(0,j)
    def B(j):return b(0,j)
    def L(j):return mark('logrem',0,j)
    s=total(map(Y,I))
    yIy=total(Y(j)**2 for j in I)
    yXy=2*total(x(j,l)*Y(j)*Y(l) for j,l in combinations(I,2))
    for m in (Q(0),Q(1)): # affine coefficient identity
        xi=(1-2*m)/23
        left=total(L(j)-k*B(j)+(1-(1-m)*r)*k*B(j)*(1-Y(j))+
                   m*(r-1)*Y(j)**2 for j in I)
        left+=xi*total((2*r-1)*Y(j)*Y(l)+b(j,l)*(1-Y(j))*(1-Y(l))
                      for j,l in combinations(I,2))
        right=-c*(1-m+xi)*h(0)-Q(25,2)*c*xi*D
        right+=total(L(j)+(1-m-k+xi)*B(j)*Y(j)
                     +(m*(r-1)-xi*(r-Q(1,25)))*Y(j)**2 for j in I)
        right+=xi*((r-Q(13,25))*s**2-c*total(Y(j)*h(j) for j in I))
        right+=xi*c*(yIy+yXy)/2
        (left-right).zero()
    # Entropy, weights and the exact error from exchanging a weighted index.
    th=Q('.18')
    wi=1-th*(h(0)+D)
    (wi-1).mean().zero()
    (wi*h(0)+D+th*(H2+D*h(0))).mean().zero()
    (wi*total(Y(j)*(h(j)-h(0)) for j in I)
     -th*12*Y(1)*(h(1)-h(0))**2).mean().zero()
    print('Vertex identity including its positive quadratic remainder passed')

def midpoint():
    # Recover each coefficient of the conditional permutation mean, both
    # for T=0 and T=1; the formula is affine in T.
    I=range(2,25)
    for T in (Q(0),Q(1)):
        raw=Q(1,2)-x(0,1)/2+T
        raw+=total(x(0,k)+x(1,k) for k in I)/23
        raw-=(1-T)*total(x(j,k) for j,k in combinations(I,2))/comb(23,2)
        u=Q(25,24)*(Q(1,2)+T)
        K=Q(27,46)+(1-T)/253
        C=Q(1,23)+(1-T)/253
        J=25*(1-T)/506
        assert K-48*C+24*J==-u*Q(24,25)
        (raw-u+K*d(0,1)-C*(h(0)+h(1))-J*D).zero()
    print('Edge midpoint average and the three moment coefficients passed')

def sum_of_remainders():
    # The edge labels E, L and R=J^2/(96 lambda w) are formal.  Numerical
    # substitution therefore cannot conceal an incidence or factor error.
    p=Q(23,2)
    m,a,b,t,th,z,lam=map(Q,('.7435','16.5','16.218','4.8561','.18','.17','.07'))
    u0=m-a/24
    K,C,J0=map(Q,('.9787','.0781','.0753'))
    E,L,R=(mark(c,0,1) for c in ('E','L','R'))
    delta=d(0,1)
    U=m+a*delta
    i,j=h(0),h(1)
    J=-t*th*E+z*a*(2*L+8*delta**2/23)
    G=t*E+2*z*(23*m-a*delta)*L-4*z*U*delta**2/23-R
    v=(1+p*m+(p+1)*b*delta-p*a*K*delta**2-G)/(p+1)
    rem=range(2,25)
    s=[x(0,k)+x(1,k) for k in rem]
    ll=total(q**2 for q in s)-total(s)**2/23
    M=total((q-Q(1,12))**2-mark('L',0,k)-mark('L',1,k) for k,q in zip(rem,s))
    d2=-24*delta*D  # same expectation as d^2
    dH=-24*delta*H2
    # Add tau*(A4b + theta*d*A4a) - theta*d to the A6 bound.
    core=(p+1)*v+U*(z*ll-Q('.005')*total(h(k)**2 for k in rem))
    core+=t*(Q('.48')*D+Q('.1')*H2-(Q('.1401')-Q('.4538')*th)*d2+
             (1-th*i)*E)-th*D
    Cd=Q('.48')*t-th+(p*(a+Q('.96')*m)-(p+1)*b)/24
    Ch=t/10-lam-p*a*C/12-m/8-z*(5*m/3+2*a*Q('4.9')/24)/23
    C2=p*a*J0/24-t*(Q('.1401')-Q('.4538')*th)-25*u0*z/276
    assert Cd+2*Ch==Q(1356479,138000000)>Q('.00982') and Ch<0 and C2>Q('.31')
    A1=a*(Q('4.9')*H2-i**3-24*x(0,1)*i*j)/12+u0*H2/12
    A2=a*dH/192+U*i**2/100
    A3=i*J+R+lam*H2
    tail=1+Cd*D+Ch*H2+C2*d2+z*U*M+z*A1/23+A2+A3
    reduced=(core-tail).mean()
    for c,j0 in [(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1))]:
        k=48*c-24*j0-Q(24,25)
        tangent=-p*U*(1-k*delta+c*(i+j)+j0*D)
        loss=p*a*((k-K)*delta**2+(C-c)*H2/12+(j0-J0)*d2/24)
        (reduced+(tangent-loss).mean()).zero()
    # Same tilted integral as review_angles, with stricter rational endpoints.
    import review_angles as ref
    moments,r=ref.centered(23,184)
    lo,hi=ref.power(23,p,moments,r)
    low,high=ref.power(23,p+1,moments,r)
    for ratio in (low/hi,high/lo):
        b0=(Q(3,2)*ratio-Q(24,25))/22
        assert b0>Q('.06935772')
        assert 0<ratio/23+22*b0/253<C and 25*22*b0/506>J0
    k0=Q(27,46)*(Q(16,25)+Q(44,3)*Q('.06935772'))+22*Q('.06935772')/253
    assert p*a*(k0-K)==Q('.011913')>Q('.01')*(1+th)
    assert C2>th*Q('.00982')
    print('A4a, A4b, A6 to A7 coefficient identity passed')
    print('Monomials before symmetry',len((core-tail).v),'reduced',len(reduced.v))


def bernstein():
    # Recover the two degree <=7 polynomials by rational interpolation at
    # each arm's eight equidistant nodes. Start with *uncleared* A.4.
    p=Q(23,2)
    m,a,b,t,th,z,lam=map(Q,('.7435','16.5','16.218','4.8561','.18','.17','.07'))
    def fn(x):
        d=x-Q(1,24)
        E=Q('9.9')*d*d/(1+Q('.56')*x)
        U=m+a*d
        L=max(0,x-Q(1,12))**2
        w=Q(1,96)+3*x*x/4
        J=-t*th*E+z*a*(2*L+8*d*d/23)
        G=t*E+2*z*(23*m-a*d)*L-4*z*U*d*d/23-J*J/(96*lam*w)
        V=(1+p*m+(p+1)*b*d-p*a*Q('.9787')*d*d-G)/(p+1)
        Z=96*lam*w*(1+Q('.56')*x)**2
        assert U>=Q('.056') and Z>0
        return (V-Q('.056'))*Z,(Q('1.06')*U-V)*Z
    rows=[]
    for l,r in [(0,Q(1,12)),(Q(1,12),1)]:
        mat=[]
        for j in range(8):
            v=Q(j,7)
            mat.append([comb(7,i)*v**i*(1-v)**(7-i) for i in range(8)]+list(fn(l+(r-l)*v)))
        for i in range(8):
            m0=mat[i][i]
            assert m0
            mat[i]=[z/m0 for z in mat[i]]
            for j in range(8):
                if j!=i:mat[j]=[b0-mat[j][i]*c for b0,c in zip(mat[j],mat[i])]
        for i in (8,9):
            rows.append([int(a0[i]*10**7) for a0 in mat])
    assert rows==[
        [2,148007,296409,459741,652667,889858,1185844,1554872],
        [2349,125,2095,8368,20280,40578,73611,125535],
        [1554872,5614174,18485892,58905450,139948226,244556783,284050825,43813128],
        [125535,696699,3579201,17190892,77850985,282772724,840073326,2131607941]]
    assert all(z>0 for r in rows for z in r)
    assert ((1+p*m)/(p+1))**25>m**23
    print('All 32 Bernstein coefficients have the printed positive lower bounds')

def star():
    # Distances on the affine hyperplane sum a_i=1 for the star Gram example.
    X=[[Q(1,6) if (i==0)!=(j==0) else Q(0) for j in V] for i in V]
    assert 24*Q(1,6)**2<1
    h=[sum(row)-1 for row in X]
    D=-sum(h)/25
    th=Q('.18')
    w=[1-th*(z+D) for z in h]
    assert h==[3]+[-Q(5,6)]*24 and D==Q(17,25)
    assert min(w)>0 and sum(w)==25
    # Inverse Gram applied to the all-ones vector.
    v=[15]+[Q(7,2)]*24
    assert all(v[i]-sum(X[i][j]*v[j] for j in V)==1 for i in V)
    assert 1-Q(1,sum(v))==Q(98,99)
    def Y(i,j):
        b=Q(24,25)*(X[i][j]-Q(1,24))
        t=Q('.85')*b
        return t/(1+t)
    err=sum(w[i]*Y(i,j)*(h[j]-h[i]) for i in V for j in V if i!=j)/25
    assert err==Q(80937,344375)>0
    assert err==th*sum(Y(i,j)*(h[i]-h[j])**2 for i,j in edges)/25
    assert (X[0][2]-X[1][2])**2/(2+2*X[0][1])==Q(1,84)
    print('Star simplex, weighted swap discrepancy',err,'projection loss',Q(1,84))

def selections():
    # In D2 notation check all four signed half-sums for each pair of
    # coordinate diameters. Over this class the original 24 axes are
    # orthogonal, and any other line has squared length at least 10.
    n=range(24)
    for i,j in combinations(n,2):
        for u,v in product((-1,1),repeat=2):
            assert (u+v)%2==0 and 4**2*(u*u+v*v)==8*4
    e=Q(1,10**6)
    for r in range(24):
        # The unchanged subspace is the first r axes, plus e_r-e_{r+1}
        # if r<2.  B is the matrix of the orthogonal complementary projection.
        def b(i,j):
            z=Q(int(i==j and i>=r))
            if r<2:
                f=lambda j:int(j==r)-int(j==r+1)
                z-=Q(f(i)*f(j),2)
            return z
        B=[[b(i,j) for j in n] for i in n]
        assert all(B[i][j]==B[j][i]==sum(B[i][k]*B[k][j] for k in n) for i in n for j in n)
        a,c=(r,r+1) if r<2 else (0,1)
        assert all(B[i][a]==B[i][c] for i in n)
        qs=[8+4*e*B[i][i] for i in n]
        assert min(qs)>=8 and max(qs)<=8+4*e and qs.count(8)==r
        assert min(qs)==(8 if r else 8+2*e)
        assert 2*Q(qs.count(8),24)!=2
        assert 2*sum(Q(1,qs.count(min(qs))) for q in qs if q==min(qs))==2
    print('All 24 numbers of surviving axes from 0 to 23 invalidate the fixed weight')

if __name__=='__main__':
    vertex()
    midpoint()
    sum_of_remainders()
    bernstein()
    star()
    selections()
