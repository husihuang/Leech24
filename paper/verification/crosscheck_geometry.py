"""Arithmetic for the cone integrals and facet rank bound.
No coefficient files or other verifiers are read.
"""
from fractions import Fraction as F
from math import comb, factorial, prod

def moments():
    # E_k = E (1-sum u_i^2)^k for the uniform measure on the simplex.
    # For the last coordinate t ~ Beta(1,n-1), the new slack is
    # 2t(1-t) + (1-t)^2 * old_slack, independently rescaling the other u_i.
    # We store E_k * (n+2k-1)! / ((n-1)! k!) as an integer.
    N=180
    fac=[factorial(i) for i in range(2*N+25)]
    a=[1]+[0]*N
    for n in range(2,25):
        a=[sum((a[j]<<(k-j))*(fac[n+k+j-2]//fac[n+2*j-2])
               for j in range(k+1)) for k in range(N+1)]
        if n>=23:
            val=[F(x*fac[n-1]*fac[k],fac[n-1+2*k]) for k,x in enumerate(a)]
            assert val[0]==1 and val[1]==F(n-1,n+1)
            yield n,val

def integral(n,t,p,inc=0):
    rho,scale=(F(1,2),F(12,25)**int(p)) if n==24 else (F(2,3),F(4,5)**int(2*p))
    # Bound the unused tail using 1-sum u_i^2 <= 1-1/n.
    c=scale
    lo=F(0)
    for k,x in enumerate(t[inc:]):
        lo+=c*x
        c=c*rho*(p+k)/(k+1)
    ratio=rho*F(n-1,n)*(p+k+1)/(k+2)
    assert ratio<1
    hi=lo+c*F(n-1,n)*t[-1]/(1-ratio)
    assert hi-lo<F(1,10**12)
    return lo,hi

def integrals():
    upper=F("3.141592653589794")
    for n,t in moments():
        if n==23:
            p=F(23,2)
            U=integral(n,t,p)
            V=integral(n,t,p+1)
            W=integral(n,t,p+1,1)
            assert U[0]>F("321.1342")
            assert 4096*4**12*factorial(12)*upper**11/(24*factorial(24))<F(".650353")
            for s in U:
                for a in V:
                    for b in W:
                        x=(a-b)/s
                        y=b/(22*s)
                        assert 0<y<F(".0694") and x>y and x+p*y>F(".9289")
                        assert (x-y)*F("2.915")/2+y<F(".161")
                        assert (F(27,46)*a+b/253)/s>F(".9787")
                        assert (a/23+b/253)/s<F(".0781")
                        assert 25*b/(506*s)>F(".0753")
        else:
            U=integral(n,t,F(12))
            V=integral(n,t,F(13))
            assert 4096*upper**12/(25*factorial(12)*U[0])<F("1.282678")
            for s in U:
                for a in V:
                    assert F(".07216096")<1-25*a/(24*s)<F(".07216097")
        print("simplex coordinates, lower integral (10^-10)",n,int(U[0]*10**10))

def jensen(b,m):
    k=F(".85")
    c=F(".96")
    l=1/k
    xi=(1-2*m)/23
    t=k*b
    den=(1+t)**2*(1+t/3)*(1+7*t/9)
    I=k*k/8*(1/(1+t/3)+3/(1+7*t/9))
    V=I+(1-m-k+xi)*k/(1+t)+(m*(l-1)-xi*(l-F(".04")))*k*k/(1+t)**2
    return (24*c*c*V*(1+F(".56")*(F(1,24)+b/c))-F("9.9"))*den
def interpolate(f,l,h,d=4):
    t=[f(l+(h-l)*j) for j in range(d+2)]
    a=[F(0)]*(d+1)
    b=[F(1)]
    for i in range(d+1):
        for j,e in enumerate(b):a[j]+=e*t[0]
        t=[q-r for q,r in zip(t[1:],t)]
        b=[(x-i*y)/(i+1) for x,y in zip([0]+b,b+[0])]
    assert not t[0]
    return a

def vertex():
    # The Jensen bound and its product of four linear denominators give
    # a polynomial of degree at most four in u=b+1/25.
    for m in [F(".07216096"),F(".07216097")]:
        v=interpolate(lambda b:jensen(b,m),-F(".04"),F(".96"))
        assert all(x>F(y) for x,y in zip(v,(".008","-.031","0",".21","0")))
    assert F(".008")-F(".031")/4>0 and 3*F(".21")/16>F(".031")
    print("Vertex bound by two Jensen integrals passed")

def discriminant():
    # Upper bound for the first line of (14).
    s=F(".01")
    d=F(".74")
    z=F(".21")
    l=12+d/(2*(1+z))
    r=12+d/2
    assert 1>2*z+z*z
    assert F(".5")+2*s+2*s*s<F(".521")
    assert -F(".0206")*l-F(".0376")+d*z*(1-z)/(1+z)<-F(".189")
    assert F(".0376")*r+F(".0004")*r*r+d*(d-2)<-F(".406")
    assert 12*d==F("8.88")
    # Lower affine bound for the argument of the positive part.
    assert z*z/(1+z)<F(".0365") and z/(1+2*z)<F(".148")
    assert 25*(1+z)/(1+2*z)>F("21.3")
    assert F("1.18")+F(".02")*d/2+25*(F(23,1600)+F(".148")/20)<F("1.732")
    p=F("1.765")
    assert p==F(".515")+F(25,20) and p*p>F(".521")
    for w,bound in [(F(0),F("-.236")),(F(".0365"),F("-.188"))]:
        b=-F("1.732")+F("21.3")*w
        D=(2*p*b+F(".189"))**2-4*(p*p-F(".521"))*(b*b+F(".406")-F("8.88")*w)
        assert D<bound and -F(".406")+F("8.88")*w<0 and b<0
        print("rank discriminant at",w,"=",D)

def rank():
    # Independent enclosures for (14). Use x=z/(1+2z) and y=Y-x,
    # the largest summand and the sum of the other 23. Their contribution
    # to Z is at least x^2/(1-2x)+y^2/(23-2y) by convexity.
    s=F(1,100)
    d=F(37,50)
    def test(a,b,c,e,depth):
        # a<=x<=b, c<=y<=e. No use of the convexity in Y of (14).
        assert depth<50
        if c>23*b or a+c>=2:return 1
        y=a+c
        Y=min(b+e,2)
        X0=24-2*Y
        X1=24-2*y
        z=b/(1-2*b)
        Z=a*a/(1-2*a)+c*c/(23-2*c)
        D=d/(2*(1+z))
        A=X1/2+D
        pos=max(0,(Z+2*s*y+s*s*X0)/(4*s)-1-2*s*A)
        # Recombine terms before bounding:
        #  Y^2/2 - 2s*A*Y - s^2*A*X + Dz*(2Y+Xz)
        #  + 4s*A*(1+s*A) + d*(d-2) - penalty
        lo=X0/2+D
        rhs=(Y*Y/2-2*s*lo*y-s*s*lo*X0+D*z*(2*Y+X1*z)+
             4*s*A*(1+s*A)+d*(d-2)-pos*pos)
        if rhs<0:return 1
        if 10*(b-a)>e-c:
            h=(a+b)/2
            return test(a,h,c,e,depth+1)+test(h,b,c,e,depth+1)
        h=(c+e)/2
        return test(a,b,c,h,depth+1)+test(a,b,h,e,depth+1)
    count=test(F(0),F(21,142),F(0),F(2),0)
    print("facet boxes (transformed coordinates)",count)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    integrals()
    vertex()
    discriminant()
    rank()
    print("Second geometry calculation passed")
