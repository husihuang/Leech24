"""Uniform stability calculation, with the squared covering radius up to 2+10^-6.
Imports parameter lists and the second radial implementation. Run in addition
to the original checks and verify_margin.py. Python standard library only.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parent))
import crosscheck_radial as radial
import verify_analytic as values

eta=F(1,10**6)
c=eta/2
delta=F(1,10**5)
f=1+25*c

def preliminary():
    # An almost maximal class supplies a full frame.
    d=F(".00325")
    assert d*d>delta+c and (1+c+d)**2<1+F(".0068")
    assert 24*F(".0068")==F(".1632")
    assert F(".1632")**2<F(".048") and F(".1632")<F(".2")
    assert F("1.1632")*F("2.56")<3
    assert 8*(1-delta)+(8+4*eta)<16
    # Two half-integral slices. First get r0>=3/2-O(eta), second r0 near 2.
    assert 6/(4+26*eta)>F("1.49")
    assert F("1.49")**2+23*F(".49")**2>(4+26*eta)*F("1.5")
    assert (2-13*eta)*2+24*eta<8/(2+eta)
    step=F(".0038")
    assert step*step>14*eta
    assert 2+eta<F('1.415')**2
    assert eta+2*step*F("1.415")+step*step<F(".011")
    assert (4+50*eta+5*F(".011"))*(2+eta)<F("8.25")
    # t=16-sqrt(210) and the height-three facet estimate.
    a=F("1.50862")
    assert (16-a)**2>210 and a>1
    assert a*a+11*(a-1)**2>(2+14*eta)*F("2.56")
    assert 25>F("2.56")*(8+4*eta)
    # Bound the logarithmic loss by 1000*eta, both before and after /rho.
    assert 12*F("4.8561")*(f-1)<F(".85")*1000*eta
    # w(rho) <= .7 for rho>=.85 by log(t)>=1-1/t.
    assert 1-F("4.8561")*(1-1/(F("1.282678")*F(".85")))<F(".7")
    assert 12*F("4.8561")*(f-1)+700*eta<2000*eta*F(".85")**2
    assert 4+(f/3)<8 and F("0.1")>4*eta
    print("Almost maximal classes, dual lengths and logarithmic error passed")

def rank():
    s=F(".01")
    z=F(".210014")
    # (1-46c) sum x_i^2 <= 4s+8c, hence sum x_i^2 <= 4s+11c.
    assert 11-46*(4*s+11*c)>8
    assert (z-s)**2>4*s+11*c
    assert 23*(4*s+11*c)<F(".96")**2
    assert 23*s+F(".96")<2
    assert 22/(1+2*s)>1/(1-2*s)
    assert 22*(2-s)/(1+2*s)>(2+s)/(1-2*s)
    assert 2*(4*s+11*c)+8*23*s*s+s*s/(1-2*s)<11*s
    # Compare at the right endpoint s=.01. The increase is below .002.
    assert 4*13*(1+(2*s+c)*13)<66
    assert F(11,4)+26*s<4
    assert 66*c+6*4*c/s<F(".002")
    d=F(".74")
    l=12+d/(2*(1+z))
    assert 1>2*z+z*z
    assert -F(".0206")*l-F(".0376")+d*z*(1-z)/(1+z)<-F(".189")
    assert z*z/(1+z)<F(".0365") and z/(1+2*z)<F(".148")
    assert 25*(1+z)/(1+2*z)>F("21.3")
    for w in (F(0),F(".0365")):
        b=-F("1.732")+F("21.3")*w
        p=F("1.765")
        q=p*p-F(".521")
        D=(2*p*b+F(".189"))**2-4*q*(b*b+F(".406")-F("8.88")*w)
        assert q>0 and -D>4*q*F(".018")
        assert -F(".406")+F("8.88")*w<-F(".018") and b<0
    assert 4*s+11*c<4*F(".101")**2
    assert F(".5")-12*c>F(".49")
    assert ((1-s)+(F(".5")-s-12*c))/2-F(".101")>F(".49")
    print("Perturbed facet rank passed")

def shape():
    w=F(".185")
    s=F(".01")
    assert (w+s)**2/(1+w)+88*s*s/(1+s)>4*(s+c)
    assert 2*(w+s)/(1+w)+176*s<4
    # For s>=.00033 the inverse diagonal argument loses only c/(5*s).
    # Below that threshold, small Frobenius norm suffices.
    m=F(".00033")
    assert c/(5*m)<m
    assert 4*(m+c)*(23+c)<F(".175")**2
    assert 12*5*m+F(".175")**2/2<F(".2")**2
    assert 1-s-F(".101")**2/F(".49")>F(4,5)
    assert 4*(1+w)*(1+c/delta)<5
    assert 4*(s+c)*(1+w)<F(".048")
    assert F(".8")/F(".49")-1<1
    X=20*w*w+2*w*F(".735")+F(".048")
    for k,b in ((16,4),(22,3)):
        r=32-(k+4+b*F(".745")+(4-b)*w)
        assert r>0 and r*r>4*b*X
    # Required monotonicity of the trace bound and the displaced density test.
    assert 23-44*s-21*c>22
    assert (s+c)*(23+c)<1
    assert 4*F(".0025")*(23-22*s)>F(".4")**2
    assert F(".8")*(F(".0001")-2*c)>4*c*(23+c)
    ends=list(map(F,(".030",".045",".058",".080",".011",".019",".030",".042",".056",".080")))
    for i in range(14):
        T,H,_,_,_,_=getattr(values,"part%d"%i)()
        x=ends[i//2 if i<8 else i-4]/8
        assert (T+22*x-2*c)**2>4*(x+c)*(23-22*x+c)
        assert F(".3")<=T<=F(".735") and F(".119")<=H<=F(".562")
        B=F("23.75") if x==s else F("23.71")
        R=F("1.36")
        assert 23+T+x<B and (1+(T+x)/23)**2*(1+w)<R*(1-x)**2
        assert 4-216*x>0 and 4-48*(T+24*x)/B>0
        for k,lim in ((F(1,2),H),(F(11,24),F(".546"))):
            assert 12*(F(1,23)-R/B)+k>0
            assert 12*(4*x+2*x*F(".3")-108*x*x+5*c)+k*F(".09")<lim
            for t in (F(".3"),T):
                m=x*x+(t+x)**2/23+R*(4*(x+c)-(t+24*x)**2/B)
                assert 12*m+k*t*t<lim
    assert F(".22")-F(".8")*F(".562")>-F(".23")
    assert 12*(4+2*F(".22"))/22+F(".11")<F("2.532")
    assert (1-F(".8")*F("2.532"))*F(".22")-48*c>-F(".23")
    assert 8192*F(".85")*(1-F(".115"))>6144
    assert 8192*F("1.01")*(1+F(".1632")/24)**12<10240
    assert 2400*eta<F(24,101) and 3600*eta<F(1,175)
    print("Trace, centered variance, determinant and inverse checks passed")

if __name__=="__main__":
    preliminary()
    rank()
    shape()
    radial.audit(eta)
    print("Uniform stability calculation passed at",eta)
