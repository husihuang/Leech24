"""Verify the positive radius margin in the quantitative deformation bound.
All comparisons use exact rationals. Uses the Appendix C routines.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_rigidity import CERTS, mean_coeff, directional_line, bound_cost

eps=F(1,100)
kappa=eps/2
gap=F(".12")
def frame():
    m=F(1,20)
    c=kappa*m
    T=24*m
    assert 1-F("2.3")*m==F(".885")
    assert (2+eps*m)/F(".885")<F("1.51")**2
    assert F("1.5")*F(".885")>1+c
    # The parallel component cannot be cancelled by a perpendicular shift.
    p=F(1,4)-T/8-F(5,2)*c
    b=F(".0095")
    assert p>0 and p*p>b*(1+c)
    assert F(".3")-T/4-F("7.2")*c+b/5>0
    assert (1+c)<F("1.001")**2 and T/22+c<F(".235")**2
    assert 2*F(".885")>(F("1.001")+F(".235"))**2
    assert 24*(1-kappa)-1==F("22.88")>F("22.75")
    # Three tangent bounds with the extra 4*kappa*mu error.
    for a,d,u,v in [(".192",".0415",".216",0),(".164",".020",".092",F(7,30)),
                    (".195",".0452",".247","-.045")]:
        a,d,u,v=map(F,(a,d,u,v))
        E=4-2*a-46*d+d*d
        B=2*d-d*d-E/21
        A=2*a-a*a-B
        assert E>0 and A>F(1,3)
        for t in (0,T):
            assert a*a+22*d*d-B*t<A*(u+v*t)
        assert 8*kappa/A<gap
    assert 24+F("34.4")**2+F(".2")**2+82<36**2

def margin(n,L):
    return 10 if n==7 else (15 if L==10 else 24)

def coeffs():
    result=[]
    for n in (7,9):
        r=24//(n-1)
        # max average of a vertex from the explicit inverse of a cycle
        assert r*(F(n*n-1,8)-F(n*n-1,12))<=10
        for name,cc,rows in CERTS[n]:
            L=F(name)
            p=tuple(F(t,100000) for t in cc)
            t=F(rows[-1][0],100000)
            # For 0<=z<=eps use |(z-2)/4|<=1/2.
            deriv=t-sum(abs(p[j])*j*F(1,2)**(j-1)/4 for j in (1,2,3,4))
            assert deriv>-margin(n,L),(n,L,deriv)
            result.append((n,L,mean_coeff(n,p)))
    assert len(result)==8
    return result

def check_short():
    assert F(".184")*56+F("12.5")+gap<=23
    for J,K,L,u in [(56,23,10,"7.086"),(93,"29.8",10,"9.841"),
                    (93,"29.8",18,"13.622"),(118,"34.4",18,"16.642")]:
        assert F(".184")*J+F("12.5")+gap<=F(K)
        assert F(u)<min(L-margin(9,L)*eps,F(2*(J-23),9)-11*eps)
    # No density or covering input needed if J>=101; eps=1/20 also works.
    assert F("16.642")<min(18-F(24,20),F(2*(101-23),9)-F(11,20))

def boxes(certs):
    S=F("34.6")
    bounds=[F(0)]+[F(i,20) for i in range(20,43)]+[F("2.3")]
    worst=F(0)
    count=0
    for l,r in zip(bounds,bounds[1:]):
        v,w=directional_line(l,r)
        assert v>0
        A=1+r
        slopes=[(F(1),F(-1)),(312/(7*S),-2*A/7),(v,w)]
        for b in range(91,541):
            i=F(b,4)
            j=i+F(1,4)
            K=min(F("34.4"),r-1+gap+
                  min(F(".432")*j,F(".184")*j+F("11.2"),F(".494")*j-F("2.16")))
            if i==135:assert K==F("34.4")
            U=min(S*(K+A)/312,(K/7-w)/v)
            assert U>0
            values=[]
            for n,L,m in certs:
                rhs=min(L-margin(n,L)*eps,2*(i-(n+1)*r)/n-11*eps)
                if rhs>0 and m[3]+7*m[4]*(K-A)<0:
                    values.append(bound_cost(m,U,K,A,slopes)/rhs)
            assert values and min(values)<1
            count+=1
            if min(values)>worst:
                worst=min(values)
                peak=(l,r,i,j)
    assert count==24*450 and worst<F(".995292")
    print("Quantitative rectangles, ratio (millionths, rounded up)",
          count,1+int(worst*10**6),peak)


def simplex():
    # The 25-cycle coordinates are verified by verify_model.py.
    # Green kernel of the unit-edge cycle, acting on mean-zero vectors.
    from math import comb
    n=25
    u=[F(52,25)-F(i*(n-i),2*n) for i in range(n)]
    assert sum(u)==0
    assert all(2*x-u[i-1]-u[(i+1)%n]==int(i==0)-F(1,n)
               for i,x in enumerate(u))
    v=sum(4*x*x+2*x*u[i-1] for i,x in enumerate(u))
    assert v==F(16276,125)<F("11.42")**2
    assert F(52,25)+F("11.42")+F(".271")<F(2,25)*175
    # Traces of the centered second moment of the 25 vertices.
    def trace(k):
        return (24*(-F(1,12))**k+
                sum(F(comb(k,j)*comb(2*j,j),n**(j-1))*(-F(1,12))**(k-j)
                    for j in range(1,k+1)))
    p2,p3,p4=trace(2),trace(3),trace(4)
    assert trace(1)==0 and (p2,p3,p4)==(F(11,150),-F(1,4500),F(307,900000))
    d=299
    alpha=(F(2*d-1,24)+F(1,2))/(d+2)
    c3=F(8*24,26*28*23*22)
    c4=F(48,24*26*28*30)/(F(23,24)**4+F(23,24**4)-alpha*F(23,24)**2)
    assert c3>0 and c4>0 and p4<alpha*p2*p2
    t=p2/d
    m=c3*p3
    w=3*p2*p2/(d*(d+2))+c4*(1-alpha)*(p4-alpha*p2**2)
    assert (t,m,w)==(F(11,44850),-F(1,8633625),F(901,5396015625))
    r=F(".0161")
    b=F(".271")
    assert p2<b*b and r<b
    value=b*r**3+(r*r-b*r)*t-(b+r)*m-w
    assert value<-F(9,10**9)
    assert (F(1,14)-F(2,36))**2<r*r*(1-F(24,36**2))
    assert F(4,24)>F(1,14)**2
    assert F(24,23)*(F(92,625)-F(1,12))>F(".0666")
    assert F("34.6")==10*F("3.3")+F("1.6")
    assert 24+10*F("3.3")**2+F("1.6")**2==F("135.46")
    K=F("34.4")
    a=F(".0333")
    z=2+a*(K-F("3.3"))
    assert 288*a*z<F("34.6") and 144*z*z>1+F("135.46")+F("34.6")*K
    print("25-cycle, ball displacement, fourth moment, 1/14 and 1/12 slopes passed")

if __name__=="__main__":
    frame()
    simplex()
    check_short()
    boxes(coeffs())
    print("Quantitative deformation bounds passed")
