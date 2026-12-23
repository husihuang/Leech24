"""Independent cone inequalities and integration in dimension 24.
Only exact Python rational and integer arithmetic. No imported verifiers.
"""
from fractions import Fraction as Q
from math import factorial as fac, comb, prod
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

def lower_digits(a,d=12):
    q=int(a*10**d)
    return str(q//10**d)+'.'+str(q%10**d).zfill(d)

def prove_pi():
    # For positive x, the alternating series bounds atan(x).
    # atan(1/2)+atan(1/3)=pi/4.
    def sides(r):
        v=sum(Q((-1)**i,(2*i+1)*r**(2*i+1)) for i in range(36))
        return v,v+Q(1,73*r**73)
    lo,hi=zip(sides(2),sides(3))
    assert Q('3.141592653589793')<4*sum(lo)<4*sum(hi)<Q('3.141592653589794')

def square_moments(n,N):
    # g(n,k)=[t^k] (sum (2i)! t^i / i!)^n. The differential equation
    # F=1+2tF+4t^2 F' gives a recurrence linear in n times N.
    v=[1]+[0]*N
    for a in range(1,n+1):
        for k in range(1,N+1):
            q,r=divmod((2*a+4*(k-1))*v[k-1],a)
            assert not r
            v[k]+=q
    out=[Q(v[k]*fac(n-1)*fac(k),fac(n+2*k-1)) for k in range(N+1)]
    assert out[:3]==[1,Q(2,n+1),Q(4*(n+5),(n+1)*(n+2)*(n+3))]
    return out

def centered(n,N):
    # q/qcenter-1=(A+B*T)/C, T=sum u_i^2.
    A,B,C=(-11,25,36) if n==24 else (-23,50,48)
    r=max(abs(Q(A*n+B,C*n)),abs(Q(A+B,C)))
    assert r<1
    # q=(25/24)(1+T) or (25/24)(1/2+T).
    assert Q(A,C)+1==(Q(25,36) if n==24 else Q(25,48))
    assert Q(B,C)==(Q(25,36) if n==24 else Q(25,24))
    t=square_moments(n,N)
    # Common denominator with integer moments.
    d=fac(n+2*N-1)
    w=[u*d*B**i for i,u in enumerate(t)]
    assert all(y.denominator==1 for y in w)
    w=[int(y) for y in w]
    v=[]
    for k in range(N+1):
        a=sum(comb(k,j)*w[j]*A**(k-j) for j in range(k+1))
        v.append(Q(a,d*C**k))
        assert abs(v[-1])<=r**k
    return v,r

def power(n,s,v,r):
    # Taylor with absolute, two-sided tail, allowing either sign about the center.
    t=Q(2,3)**int(s) if n==24 else Q(1)
    total=0
    for i,u in enumerate(v):
        total+=t*u
        t*=-Q(s+i,1+i)
    m=len(v)
    h=r*(s+m)/(1+m)
    assert h<1
    e=abs(t)*r**m/(1-h)
    assert 0<e<Q(1,10**20)
    return total-e,total+e

def integration():
    prove_pi()
    pi=Q('3.141592653589794')
    for n in (24,23):
        v,r=centered(n,184)
        p=Q(n,2)
        lo,hi=power(n,p,v,r)
        L,H=power(n,p+1,v,r)
        assert lo>0 and L>0
        ratios=L/hi,H/lo
        assert lower_digits(lo)==lower_digits(hi)
        print('Simplex integral in dimension',n,'in 10^-12 bin starting',lower_digits(lo))
        if n==24:
            assert 4096*pi**12/(25*fac(12)*lo)<Q('1.282678')
            m=[1-x*Q(25,24) for x in ratios]
            assert Q('.07216096')<min(m)<=max(m)<Q('.07216097')
            print('m in bin',lower_digits(min(m)),lower_digits(max(m)))
        else:
            assert 4096*4**12*fac(12)*pi**11/(fac(24)*24)<Q('.650353')
            assert lo>Q('321.1342')
            for R in ratios:
                # a=(E T/z_*), 22b=E (1-T)/z_* under the tilted measure.
                a=Q(24,25)-R/2
                b=(R-a)/22
                k=Q(27,46)*R+22*b/253
                c=R/23+22*b/253
                j=25*22*b/506
                assert k-48*c+24*j==-Q(24,25)
                assert k>Q('.9787') and 0<c<Q('.0781') and j>Q('.0753')
                assert a>b>0 and b<Q('.0694')
                assert Q('1.415')**2>2
                assert a+p*b>Q('.9289') and (a-b)*Q('2.915')/2+b<Q('.161')
                print('a0 b0 k c j',*(lower_digits(x) for x in (a,b,k,c,j)))

class Poly(tuple):
    # Ascending coefficients. Endpoints are checked separately by strict signs.
    def __new__(cls,v):
        if not isinstance(v,(tuple,list)):v=(v,)
        return tuple.__new__(cls,map(Q,v))
    def __add__(p,q):
        q=Poly(q)
        return Poly([(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0)
                     for i in range(max(len(p),len(q)))])
    __radd__=__add__
    def __neg__(p):return Poly([-x for x in p])
    def __sub__(p,q):return p+(-Poly(q))
    def __rsub__(p,q):return Poly(q)+(-p)
    def __mul__(p,q):
        q=Poly(q)
        z=[0]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(q):z[i+j]+=a*b
        return Poly(z)
    __rmul__=__mul__
    def __pow__(p,n):
        assert type(n)==int and n>=0
        a=Poly(1)
        for i in range(n):a=a*p
        return a
    def __truediv__(p,t):return p*(1/Q(t))
    def __call__(p,t):
        a=0
        for v in reversed(p):a=a*t+v
        return a
    def positive(p,l,r,depth=0):
        assert depth<22 and l<r and p(l)>0 and p(r)>0
        # Descartes rule after x=(l+r*T)/(1+T).
        t=Poly([l,r])
        u=Poly([1,1])
        x=sum(a*t**i*u**(len(p)-1-i) for i,a in enumerate(p))
        if min(x)>=0:return 1
        mid=(l+r)/2
        return p.positive(l,mid,depth+1)+p.positive(mid,r,depth+1)

def vertex():
    c=Q(24,25)
    k=Q(17,20)
    th=Q('.18')
    t=Q('4.9')*th
    assert Q('4.9')**2>24 and t==Q('.882')
    # Entropy and |Y|, with an infinite-series tail.
    assert sum(t**j/((j+1)*(j+2)) for j in range(80))+t**80/(81*82*(1-t))<Q('.82')
    assert 2*k*c/(1-k*c/24)<Q('1.69')
    for m in (Q('.07216096'),Q('.07216097')):
        d=1/k-Q('0.52')
        xi=(1-2*m)/23
        assert 0<xi*c*c/(4*d)<Q('.0131') and c*(1-m-23*xi/2)==Q('.48')
        assert 1-(1-m)/k==m*(2-1/k)-23*xi*(1/k-1)
        assert Q('.48')-2*Q('.0131')==Q('.4538')
        # The weighted logarithmic estimate, before rounding.
        eta=th*(c*(1-m+xi)-Q('.82')*th)
        loss=xi*(Q('1.69')*c*th+max(k*c*c,c*c/(4*d*(1-th))))
        assert eta>Q('.14019133')>Q('.1401') and loss<Q('.04000824')<Q('.0401')
        print('Vertex gain and loss, 12 digits',lower_digits(eta),lower_digits(loss))
        # Integrate t/(1+k*b*t) by Jensen on two intervals. Test the
        # five printed coefficients and, separately, the whole interval.
        b=Poly([-Q(1,25),1])
        y=k*b
        D=1+y
        E=1+y/3
        F=1+7*y/9
        v=(1-m-k+xi)*k*D+k*k*(m*(1/k-1)-xi*(1/k-Q(1,25)))
        p=24*c*c*(1+Q('.56')*(Q(1,24)+b/c))*(k*k*D**2*(F+3*E)/8+v*E*F)
        p=p-Q('9.9')*D**2*E*F
        assert len(p)==5 and all(a>Q(t) for a,t in zip(p,('.008','-.031','0','.21','0')))
        print('Jensen polynomial pieces',p.positive(Q(0),c))

def edge():
    g=Q('.36')
    R=g*Q('1.415')
    assert 0<R<1
    assert sum(R**i/(2+i) for i in range(40))+R**40/(42*(1-R))<Q('.783')
    retained=g*Q('.9289')-g*g*(Q('.161')+Q('.783')*Q('1.06'))-(g*Q('.0694'))**2/(4*Q('.005'))
    assert retained==Q('.1747629792')>Q('.1747')
    p=Q(23,2)
    m,a,b,tau=map(Q,('.7435','16.5','16.218','4.8561'))
    th,z,lam=map(Q,('.18','.17','.07'))
    u=m-a/24
    assert u>0
    x=Poly([0,1])
    delta=x-Q(1,24)
    U=m+a*delta
    W=Q(1,96)+3*x*x/4
    D=1+Q('.56')*x
    E=Q('9.9')*delta**2
    Z=96*lam*W*D**2
    for l,h in [(Q(0),Q(1,12)),(Q(1,12),Q(1))]:
        A=(x-Q(1,12))**2 if l else Poly(0)
        J=-tau*th*E+z*a*(2*A+8*delta**2/23)*D
        G=tau*E*96*lam*W*D+z*(2*(23*m-a*delta)*A-4*U*delta**2/23)*Z-J**2
        V=((1+p*m+(p+1)*b*delta-p*a*Q('.9787')*delta**2)*Z-G)/(p+1)
        assert U(l)>0
        counts=(Q('1.06')*U*Z-V).positive(l,h)
        print('Edge V <= 1.06 U',l,h,'pieces',counts)
    # Coefficients collected before and after tightening (A4b).
    for gh,gd in [(Q('.099'),Q('.14')),(Q('.1000'),Q('.1401'))]:
        row=Q('4.9')
        d=tau*Q('.48')-th+(p*(a+m*Q(24,25))-(p+1)*b)/24
        h=tau*gh-p*a*Q('.0781')/12-m/8-lam-z*(2*m+2*a*row/24-8*m/24)/23
        d2=-tau*(gd-th*Q('.4538'))+p*a*Q('.0753')/24-25*u*z/(12*23)
        assert d>0 and d2>Q('.31') and h<0
        assert d+2*h==(Q(1356479,138000000) if gh==Q('.1') else Q(80977,690000000))
        assert d+2*h>(Q('.00982') if gh==Q('.1') else Q('.000117'))
        print('H2 constant',gh,'Cd, Ch, Cd+2Ch, C2',d,h,d+2*h,d2)

if __name__=='__main__':
    integration()
    vertex()
    edge()
    print('Independent cone integral and edge checks passed')
