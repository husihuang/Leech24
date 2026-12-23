"""Check how the three radial codes assemble the mathematical assertions.
Replace numerical enclosures by formal atoms in isolated in-memory namespaces.
This file only checks transcription, signs and coverage.  The actual interval
inequalities are checked in the three unmodified scripts, run separately.
"""
from fractions import Fraction as Q
from itertools import chain
from math import comb, factorial
from functools import cache
from pathlib import Path
from collections import Counter
from contextlib import redirect_stdout
from types import FunctionType
import io
import sys

if not __debug__:
    raise SystemExit("Keep assertions enabled")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_analytic as A
import crosscheck_radial as B
import review_fourier as C

pi=Q('3.141592653589793')
eta=Q(1,10**6)
assert pi==A.p0==B.A==C.P0
assert eta==C.ETA and B.K==1000
R=range
stats=Counter()


# Sparse polynomials in the abscissa and distinct formal atoms.  The key is
# (degree in x, atom_1,...).  High powers and squares of expressions involving
# free atoms are kept as new tagged atoms with the *whole base* as part of the
# key.  Thus e.g. changing an exponent or a single coefficient changes the key.
class Expr:
    __slots__=('v',)
    def __init__(self,v):
        self.v={k:a for k,a in v.items() if a}
    def __neg__(self): return Expr({k:-v for k,v in self.v.items()})
    def __add__(self,b):
        t=self.v.copy()
        for k,v in form(b).v.items(): t[k]=t.get(k,0)+v
        return Expr(t)
    __radd__=__add__
    def __sub__(self,b): return self+(-b)
    def __rsub__(self,b): return b+(-self)
    def __mul__(self,b):
        if self is b and any(len(k)>1 for k in self.v):
            return atom('power',2,self.key())
        if not isinstance(b,Expr):
            assert isinstance(b,(Q,int)),type(b)
            return Expr({i:a*b for i,a in self.v.items()})
        t={}
        for (i,*u),a in self.v.items():
            for (j,*v),c in b.v.items():
                k=(i+j,*sorted(u+v))
                t[k]=t.get(k,0)+a*c
        return Expr(t)
    __rmul__=__mul__
    def __truediv__(self,b): return self*Q(1,b)
    def __pow__(self,n):
        assert isinstance(n,int) and n>=1
        if n==1:return self
        if n==2:return self*self
        return atom('power',n,self.key())
    def __eq__(self,b):return self.v==form(b).v
    def key(self):return tuple(sorted(self.v.items()))
    def passed(self):return active.record(self)
    def at(self,q):
        out={}
        for (i,*s),v in self.v.items():
            out[tuple(s)]=out.get(tuple(s),0)+q**i*v
        return {k:v for k,v in out.items() if v}

def atom(name,*z):return Expr({(0,(name,*z)):Q(1)})
def wave(a,u=0,p=0):return atom('exp',a,u,p)
def form(x):
    if isinstance(x,Expr):return x
    assert isinstance(x,(Q,int)),type(x)
    return Expr({(0,):Q(x)})
X=Expr({(1,):Q(1)})
P,H=atom('P'),atom('H')

def check_equal(a,b,where):
    if not (form(a)==b):
        raise AssertionError(('identity',where,len((a-b).v)))

@cache
def edge(eta,upper):
    # Directly from A.4, without clearing E and J together.  Compare both
    # sides after using Z=(96*lambda*w)*(1+.56x)^2.
    f=1+Q(25,2)*eta
    t=Q('4.8561')
    x=(X-4)/(4*f)
    d=x-Q(1,24)
    w=Q(1,96)+Q(3,4)*x**2
    s=1+Q('.56')*x
    m,a,b=map(Q,('.7435','16.5','16.218'))
    p=Q(23,2)
    U=m+a*d
    L=(x-Q(1,12))**2 if upper else form(0)
    e=Q('9.9')*d**2
    z=96*Q('.07')*w
    Z=z*s**2
    js=-t*Q('.18')*e+Q('.17')*a*s*(2*L+Q(8,23)*d**2)
    rem=2*Q('.17')*(23*m-a*d)*L-Q(4,23)*Q('.17')*U*d**2
    vg=(1+p*m+(p+1)*b*d-p*a*Q('.9787')*d**2-rem)*Z
    V=(vg-t*e*s*z+js**2)/(p+1)    # Z V
    fac=Q('.650353')*f**12/(600*Q('321.1342')*(1+1000*eta))
    return U,Z,V,fac

def anglespec(e,l,r):
    k=4+(1+Q(25,2)*e)/3
    assert l>=4 and r<=8+4*e and not l<k<r
    return edge(e,l>=k)

@cache
def bell(a):
    # Laguerre's differential equation, not a binomial expansion of L_m.
    allc=[Q(0)]*len(a)
    alt=[Q(0)]*len(a)
    for m,y in enumerate(a):
        z=Q(comb(m+11,11))*y
        for j in range(m+1):
            allc[j]+=z
            alt[j]+=(-1)**m*z
            z*=(-2*pi)*(m-j)/((j+1)*(j+12))
    return tuple(allc),tuple(alt)

def unscale(t):
    v,d=t
    assert d>0
    return tuple(Q(a,d) for a in v)

def kernels(v):
    a=tuple(v)
    ref=bell(a)
    out=[]
    for neg in (False,True):
        p=A.laguerre(a,neg)
        q=B.lag(a,neg)
        r=C.lag(a,-1 if neg else 1)
        assert unscale(p)==unscale(r)==ref[neg]
        assert unscale(B.local(q,Q(-1),Q(1)))==ref[neg]
        out.append((p,q,r))
    stats['Laguerre pairs']+=1
    return ref,list(zip(*out))

def transfer(t,g):
    if not g:return (0,)*6
    d=abs(t-8)/g
    assert d>=1
    if t>8:return (int(d<2),max(2-d,0),max(5-d,0),0,0,0)
    if d<2:return (0,0,0,1,2-d,0)
    return (0,0,-24*max(5-d,0),0,0,-2*comb(24,3)*int(d<4))

def affine(fn,l,r):
    # The definition on the open cell, recovered from its internal thirds.
    a=(2*l+r)/3
    b=(l+2*r)/3
    u,v=fn(a),fn(b)
    return u+(X-a)*((v-u)/(b-a))

def coefficient(y,g,l,r,chosen):
    # Signed D_g times the local, positive rank denominator.
    t=X/8-1
    rank=form(0)
    den=form(1)
    if 6<=l and r<=10:
        den=1+2*t
        for i,s in enumerate(y[71:91],1):
            if not s:continue
            w=affine(lambda q:min(1,max(0,i-10*abs(q-8))),l,r)
            rank+=s*w*((1-24*chosen)*den-23*t**2)/10**8
    if g:
        vect=lambda q:sum(a*b for a,b in zip(y[91:97],transfer(q,g)))
        rank+=den*affine(vect,l,r)/10**8
    return den,y[70]*chosen*den+rank

def nonpositive(t,l,r):
    # Test -t(l+(r-l)u) via nonnegative Bernstein coordinates.
    assert all(len(k)==1 for k in t.v)
    n=max((k[0] for k in t.v),default=0)
    assert n<=4
    c=[-sum(a*comb(i,k)*l**(i-k) for (i,),a in t.v.items() if i>=k)*(r-l)**k
       for k in range(n+1)]
    return all(sum(c[j]*Q(comb(i,j),comb(n,j)) for j in range(i+1))>=0
               for i in range(n+1))

def strip_errors(v,l,r):
    # For the first program the errors of every individual expo() call are
    # distinct indeterminates, including both interpolation nodes in (10).
    e={}
    plain={}
    for (i,*s),c in v.v.items():
        if any(t[0]=='err' for t in s):
            assert len(s)==1
            e.setdefault(s[0],{})[(i,)]=c
        else:plain[(i,*s)]=c
    for t in e.values():
        assert nonpositive(Expr(t),l,r),('wrong directed bound',l,r)
    stats['individual signed errors']+=len(e)
    return Expr(plain)

def prove_cover(parts,l,r):
    # Require an exact tiling, with closed extensions on both sides.
    assert l<r and parts
    for a,b in sorted(parts):
        assert a==l and a<b
        l=b
    assert l==r

def coverage(job):
    s=job.spans
    e=job.eta
    upper={'A':8+4*e,'E':38*job.b,'L':48,'D':10}[job.kind]
    g=job.g
    if job.kind=='A':
        prove_cover([(l,r) for l,r,k in s],Q(4),upper)
        return
    m=8-g if g else 8+4*e
    prove_cover([(l,r) for l,r,k in s if k],Q(4),m)
    prove_cover([(l,r) for l,r,k in s if not k],8+g,upper)
    # No missed isolated value at a discontinuity. Test all six coordinates,
    # even where their price is zero. At q=8, both endpoint choices are
    # required. A fractional weight is then covered by affinity.
    for q in sorted(set(chain.from_iterable((l,r) for l,r,k in s))):
        choices=([1] if q<8 else [0,1] if not g and q<=8+4*e else [0])
        for k in choices:
            cells=[(l,r) for l,r,z in s if z==k and l<=q<=r]
            assert cells,(job.label,q,k)
            if g:
                def extension(l,r):
                    a,b=(2*l+r)/3,(l+2*r)/3
                    return tuple(u+(q-a)*(v-u)/(b-a)
                        for u,v in zip(transfer(a,g),transfer(b,g)))
                assert transfer(q,g) in [extension(l,r) for l,r in cells]
            if job.kind=='E' and len(job.y)==42:
                assert any((q<Q(16,3))==(r<=Q(16,3)) for l,r in cells)
            stats['endpoint and choice pairs']+=1
    if not g:
        assert all(any(l<=8<=r and k==t for l,r,k in s) for t in [0,1])

@cache
def taylor():
    return Expr({(i,): (2*pi)**i/factorial(i)*(2 if i==156 else 1)
                 for i in range(157)})

def checked(fn,namespace):
    return FunctionType(fn.__code__,namespace,fn.__name__,fn.__defaults__,fn.__closure__)

class Trial:
    def __init__(self,backend,e,kind,label,raw,ab,y=(),g=Q(0),G=(),b=Q(1),mix=()):
        self.i=backend
        self.eta=e
        self.kind=kind
        self.label=(label,self.i,e)
        self.raw=raw
        self.origin=ab[0][0],ab[1][0]
        self.g=g
        self.b=b
        self.y=y
        self.mix=mix
        self.G=G
        self.spans=[]
        self.l=None
        self.r=None
        self.items=[]
        self.rays=[]
    def start(self,l,r):
        l,r=Q(l),Q(r)
        if self.l is not None:
            if (l,r)==(self.l,self.r):return
            self.finish()
        self.l,self.r=l,r
        self.errors=[]
    def range(self,l,r):
        assert (self.l,self.r)==(l,r)
    def record(self,v):
        self.items.append(form(v))
        # The Laurent code first tries to skip a vacuous test at V<0.
        # Force both the sign test and the complete square comparison.
        return self.i!=2 or len(self.items)%2==1
    def finish(self):
        l,r=self.l,self.r
        self.l=self.r=None
        reps=self.items
        self.items=[]
        assert l is not None and l<r
        left,right=l*self.b,r*self.b
        base=self.kind=='A'
        sub=self.kind=='E'
        selected=int(base or right<=8 or
                     (self.eta and not self.g and left>=8 and right<=8+4*self.eta))
        self.spans.append((left,right,selected))
        assert not left<8<right
        if sub and len(self.y)==42:assert not left<Q(16,3)<right
        if not base and not sub:
            assert self.g==0 or left>=8+self.g or right<=8-self.g
            assert all(not left<Q(t,10)<right for t in R(60,101))
            assert all(not left<8+k*self.g<right for k in (-5,-4,-2,-1,1,2,5))
        mode=self.i
        p=pi if mode!=2 else Q(0)
        scale=wave(p) if p else form(1)
        parts=-P if p else -P*wave(-pi)
        den=form(1)
        if sub:
            z=self.y[40]
            v=Q(0) if len(self.y)==41 else self.y[41]
            parts-=(z*selected+v*int(right<=Q(16,3)))*scale
            for t,k in self.mix:parts-=k*wave(p-self.b*t)
        elif not base:
            den,price=coefficient(self.y,self.g,l,r,selected)
            for a,f,phi,w in self.G:
                parts+=w*(a/(2*pi))**12*wave(p-a/2,f/2,phi)
            parts=parts*den-price*scale
        key=self.label+(l,r)
        if base and mode<2:
            got=P
        else:
            got=reps.pop(0)
            clean=strip_errors(got,l,r) if not mode else got
            check_equal(clean,parts,key+('unsquared',))
            stats['unsquared identities']+=1
        if base or (selected and self.kind=='L'):
            variants=[self.eta] if mode!=2 or r>8 or base else [Q(0),eta]
            for v in variants:
                U,Z,V,fac=anglespec(v,l,r)
                gamma=fac*(1 if base else self.y[-1])
                if mode<2:
                    if mode or base:
                        check_equal(reps.pop(0),Q('1.06')*U*Z-V,key+('V upper',))
                    diff=got**2*U**23*Z**25
                    common=(X/2)*den**2*V**25*gamma**2
                    if mode==0 and base:
                        expected=diff-common*taylor()
                    else:
                        exponential=wave(2*pi)
                        if mode==0:
                            assert self.errors and self.errors[-1][0:4]==(2*pi,0,0,True)
                            exponential+=self.errors[-1][4]
                        expected=diff-common*exponential
                else:
                    check_equal(reps.pop(0),-V,key+('V<0',))
                    expected=(got*Z)**2*(U*Z)**23-(X/2)*den**2*V**25*gamma**2
                check_equal(reps.pop(0),expected,key+('edge square',v))
                stats['edge square identities']+=1
        assert not reps,key
        stats['intervals '+str(mode)]+=1
    def rays_check(self):
        self.finish()
        coverage(self)
        lo={'A':0,'D':Q('2.56'),'L':Q('2.56'),'E':Q('.64')*self.b}[self.kind]
        end={'A':4,'D':10,'L':48,'E':38}[self.kind]
        a,b=self.rays
        if a[0]==-P:a,b=b,a
        assert a[0]==H and a[1]==lo and b[0]==-P-int(self.kind=='E') and b[1]==end
        stats['rays']+=2
        stats['rows']+=1
    def line(self,l,h):
        caller=sys._getframe(1).f_locals
        self.start(caller['l'],caller['r'])
        return l+h*(X-self.l)/(self.r-self.l)
    def shift(self,p,l,h):
        assert p==P
        self.start(l,l+h)
        return P
    def expo(self,l,h,g,j=0,p=0,up=False):
        self.range(l,l+h)
        err=atom('err',len(self.errors))
        self.errors.append((g,j,p,up,err))
        return wave(g,j,p)+(err if up else -err)
    def init_a(self):
        ns=vars(A).copy()
        def prod(*aa):
            p=aa[0]
            for z in aa[1:]:p*=z
            return p
        def ray(p,l):
            self.rays.append((p,l))
            return True
        def lag(v,neg=False):
            assert A.laguerre(v,neg)==self.raw[int(neg)]
            return H if neg else P
        def at(p):
            assert p in (P,H)
            return self.origin[int(p==H)]
        ns.update(const=form,lin=self.line,laguerre=lag,val0=at,ray=ray,
                  shift=self.shift,expo=self.expo,pos=self.record,
                  mul=prod,pw=lambda a,b:a**b,add=lambda *a:sum(a,form(0)),
                  sc=lambda a,z:a*z,constants=lambda:None,scalars=lambda:None,
                  cone_constants=lambda:None)
        ns['anglepoly']=checked(A.anglepoly,ns)
        return ns
    def params(self,p):
        assert p in self.raw
        return (P,H)[self.raw.index(p)]
    def interval(self,p,l,r):
        self.start(l,r)
        return self.params(p)
    def value(self,l,r):
        self.range(l,r)
        return X
    def formal(self,l,r,a,b=0,ph=0):
        self.range(l,r)
        return wave(a,b,ph)
    def init_b(self):
        ns=vars(B).copy()
        def ray(p,l,sign=1,offset=0):
            self.rays.append((sign*self.params(p)-offset,l))
            return 1
        d=1+25*self.eta/2
        ns.update(segment=self.value,num=form,lp=self.interval,series=self.formal,
                  certify=self.record,ray=ray,ETA=self.eta,DIL=d,KNOT=4+d/3)
        for k in ['weight','transfer','welch']:
            f=ns[k]
            ns[k]=checked(getattr(f,'__wrapped__',f),ns)
        return ns
    def init_c(self):
        ns=vars(C).copy()
        def ray(p,l,neg=False,offset=0):
            self.rays.append(((-1 if neg else 1)*self.params(p)+offset,l))
        def whole(name,l,r,test,depth=0):
            if self.kind=='A' and l==4 and self.l is not None:
                self.finish()
                coverage(self)
                self.eta=eta
                self.spans=[]
            self.start(l,r)
            assert test(l,r)
            return 1
        ns.update(Wave=Expr,positive=whole,var=self.value,values=self.interval,
                  const=form,cosine=self.formal,positive_ray=ray)
        for k in ['edge_test','prices']:ns[k]=checked(ns[k],ns)
        return ns
    def go(self,fn,*args):
        global active
        active=self
        ns=[self.init_a,self.init_b,self.init_c][self.i]()
        with redirect_stdout(io.StringIO()):
            checked(fn,ns)(*args)
        self.rays_check()


def printed(rows,dens,high):
    # Extract the six tables directly from the English LaTeX source.
    import re
    parent=Path(__file__).resolve().parents[1]
    docs=[(parent/(stub+'.tex')).read_text(encoding='utf-8-sig')
          for stub in ('radial','frame','upper','lower')]
    tables=[]
    for doc in docs:
        for tab in re.findall(r'\\begin\{table\}(.*?)\\end\{table\}',doc,re.S):
            number=len(tables)+1
            assert r'\label{tab:M'+str(number)+'}' in tab
            body=tab.split(r'\toprule')[1].split(r'\bottomrule')[0]
            lines=body.replace(r'\midrule','').strip().split(r'\\')
            assert not lines[-1].strip()
            tables.append([[j.strip().strip('$') for j in row.split('&')]
                           for row in lines[:-1]])
    assert len(tables)==6
    a,b,c,d,e,f=tables
    assert tuple(map(Q,a[0][1:]))==tuple(g for g,u,y in dens)
    assert tuple(map(Q,a[1][1:]))==tuple(u for g,u,y in dens)==tuple(Q(z,10**6) for z in C.DENS_UP)
    def lim(t):
        assert t[0]=='[' and t[-1]==']'
        return tuple(map(Q,t[1:-1].split(',')))
    bands={}
    for r in b[1:]:
        assert len(r)==6
        for k in (0,3):
            if r[k]:bands[k==3,lim(r[k])]=tuple(map(Q,r[k+1:k+3]))
    assert len(bands)==10
    for wide,z in enumerate((C.PAR1,C.PAR2)):
        for l,r,T,H0 in z:
            assert bands[wide,(Q(l,1000),Q(r,1000))]==(Q(T,1000),Q(H0,1000))
    E={}
    for j,s,u in c[1:]:E.setdefault(int(j),[]).append((Q(s),Q(u)))
    E[18]=list(zip(map(Q,d[0][1:]),map(Q,d[1][1:])))
    assert E==C.ETAB and E[18]==[(s,Q(u,10000)) for y,s,u in high]
    assert [tuple(map(Q,r[1:])) for r in e[1:]]==[
        (Q(u,1000),Q(a,10**7),Q(b,10**7)) for u,a,b in
        [(871,66356269,70097260),(872,66152371,69863299),(881,64344608,67800753)]]
    assert len(f)==16 and tuple(A.TABLE)==C.TABLE[1:]
    cells={}
    for k,(js,t,lo,hi) in enumerate(f[1:]):
        lo,hi=Q(lo),Q(hi)
        assert (lo*10**5,hi*10**5)==C.TABLE[k] and lo-hi>=Q(563,10**5)
        G,y,g,fits,TB=rows[k]
        if not k:
            assert not fits and t=='All' and js=='0,2,4,6,8'
            l,r=Q(0),Q('.08')
        else:
            assert set(map(int,js.split(',')))==set(fits)
            l,r=lim(t)
            assert bands[18 in fits,(l,r)]==TB
        assert l==g
        for j in map(int,js.split(',')):
            cells.setdefault(j,[]).append((l,r))
    assert sorted(cells)==list(range(0,19,2))
    for v in cells.values():prove_cover(v,Q(0),Q('.08'))
    print('The six tables and all ten j values agree with their inputs')

def adverse(ang,dens,rows):
    # Mutants only affect a fresh private namespace.  Require rejection
    # precisely at the advertised equality, not another exception.
    class Twice(Trial):
        def init_c(self):
            ns=super().init_c()
            f=ns['edge_test']
            ns['edge_test']=lambda u,d,l,r,w,e:f(u,d,l,r,w*2,e)
            return ns
    class Wrong(Trial):
        def init_a(self):
            ns=super().init_a()
            f=ns['tr_value']
            ns['tr_value']=lambda q,m,g,c:10*f(q,m,g,c)
            return ns
    class Sign(Trial):
        def expo(self,l,h,g,j=0,p=0,up=False):
            return super().expo(l,h,g,j,p,not up)
    class Unchosen(Trial):
        def init_b(self):
            ns=super().init_b()
            f=ns['welch']
            ns['welch']=lambda l,r,u,chosen=False:f(l,r,u,False)
            return ns
    class Phase(Trial):
        def formal(self,l,r,a,b=0,ph=0):
            return super().formal(l,r,a,b,-ph)
    def reject(trial,fn,why,*args):
        try:trial.go(fn,*args)
        except AssertionError as err:
            assert why in str(err),err
            stats['detected mutants']+=1
        else:raise AssertionError('a deliberate defect passed')
    ab,raw=kernels(ang)
    reject(Twice(2,Q(0),'A','double',raw[2],ab),C.cones,'edge square',ang)
    g,_,y=next(d for d in dens if any(d[2][91:97]))
    ab,raw=kernels(y[:70])
    reject(Wrong(0,Q(0),'D','price',raw[0],ab,y,g),A.radial,'unsquared',y,g)
    reject(Sign(0,Q(0),'D','error',raw[0],ab,y,g),A.radial,'wrong directed bound',y,g)
    G,y,g,_,_=rows[0]
    ab,raw=kernels(y[:70])
    reject(Phase(2,eta,'L','phase',raw[2],ab,y,g,G),
           C.comparison,'unsquared',y,g,G,Q('.871'))
    reject(Unchosen(1,eta,'L','choice',raw[1],ab,y,g,G),
           B.compare,'unsquared',y,g,G)
    print('Deliberate mutations rejected',stats['detected mutants'])

def driver():
    stats.clear()
    ang,dens,ee,high,bi,rows=C.load_tables()
    printed(rows,dens,high)
    assert list(ang)==A.coeff(A.ANGLE) and len(rows)==15
    assert tuple(A.BI)==bi
    assert dens==[(g,k,tuple(y)) for g,k,y in A.DENS]
    assert ee==list(map(tuple,[A.E0,A.E8,A.EH0,A.EH1,A.EH2]))
    for i,(G,y,g,fits,sh) in enumerate(rows):
        if i:
            T,H0,z,h,u,v=getattr(A,'part'+str(i-1))()
            assert (tuple(z),tuple(u),v,{k:tuple(map(tuple,a)) for k,a in h.items()},(T,H0))==(G,y,g,fits,sh)
        else:
            assert (G,y,g)==(tuple(A.G),tuple(A.Y),0)
    ab,raw=kernels(ang)
    Trial(0,Q(0),'A',0,raw[0],ab).go(A.angles)
    for e in [Q(0),eta]:Trial(1,e,'A',0,raw[1],ab).go(B.angle_density)
    Trial(2,Q(0),'A',0,raw[2],ab).go(C.cones,ang)
    print('Angle-weight algebra passed',flush=True)
    for label,(g,y,G,rho) in enumerate(
        [(g,y,(),None) for g,k,y in dens]+
        [(g,y,gs,Q('.871' if not i else '.872' if i in (1,2) else '.881'))
         for i,(gs,y,g,h,sh) in enumerate(rows)]):
        ab,raw=kernels(y[:70])
        kind='L' if G else 'D'
        def attempt(k,e):return Trial(k,e,kind,label,raw[k],ab,y,g,G)
        attempt(0,Q(0)).go(A.radial,y,g,G)
        for e in (Q(0),eta):attempt(1,e).go(B.compare,y,g,G)
        attempt(2,eta).go(C.comparison,y,g,G,rho)
    print('All comparison rows on L passed',flush=True)
    low=[((a*a+f*f)/(8*a),Q(z,sum(bi))) for (a,f,p,w),z in zip(rows[0][0],bi)]
    assert low==[(t,Q(k,sum(bi))) for t,k in A.ET]
    data=[(ee[0],low,[0,2,4]),(ee[1],low,[6,8])]
    data+=[(ee[2],[(Q('1.83'),1)],{10:158}),(ee[3],[(Q('2.11'),1)],{10:62}),
           (ee[4],[(Q('1.60'),1)],{12:434,14:275,16:254})]
    data.extend((v,[(t,1)],{18:u}) for v,t,u in high)
    assert len(data)==13
    for i,(y,mix,js) in enumerate(data):
        b=Q(5,2) if 18 in js else Q(2)
        ab,raw=kernels(y[:40])
        def one(k,e):return Trial(k,e,'E',i,raw[k],ab,y,b=b,mix=mix)
        if i<2:one(0,Q(0)).go(A.testE,y,js)
        else:one(0,Q(0)).go(A.test18 if i>=5 else A.testEH,y,mix[0][0],js)
        for e in (Q(0),eta):
            one(1,e).go(B.e_bounds,y,[(k,t) for t,k in mix],b,js,i>=2)
        one(2,eta).go(C.e_kernel,y,js,b,mix)
    print('All comparisons on E passed')
    for k in sorted(stats):print(k,stats[k])
    stats.clear()
    adverse(ang,dens,rows)

if __name__=='__main__':
    driver()
