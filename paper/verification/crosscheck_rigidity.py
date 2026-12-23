"""Alternative proof of the last step for the trace and density from the main text.
Only input from verify_rigidity: integer quartics and supporting slopes in CERTS.
Reconstruct vertices by clipping, quartics by derivative bounds, group moments
by contraction with pairings, and compare spectra by majorization.
"""
from fractions import Fraction as Q
from math import comb, prod
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_rigidity import CERTS

def vertices(n):
    # Work on the face p_0=0 with u=1+Gp, sum u=n.
    # G^+ has entries constant - d(n-d)/(2n) at cyclic separation d.
    def radius(i):
        return (i%n)*((-i)%n)
    def vertex(i):
        u=[Q(n*(i==j)) for j in range(n)]
        p=[Q(radius(i)-radius(i-j),2) for j in range(n)]
        assert p[0]==0
        assert all(1+2*p[j]-p[j-1]-p[(j+1)%n]==u[j] for j in range(n))
        return tuple(u+p)
    V={vertex(i) for i in range(n)}
    for k in range(n+1,2*n):
        # The common tight inequalities cut out the smallest face
        # containing the two vertices. Keep actual edges only.
        incidence={x:{i for i in range(k) if not x[i]} for x in V}
        W={x for x in V if x[k]>=0}
        for x in V:
            if x[k]<=0:continue
            for y in V:
                if y[k]>=0:continue
                shared=incidence[x]&incidence[y]
                if any(shared<=incidence[z] for z in V if z!=x and z!=y):
                    continue
                w=tuple((b*x[k]-a*y[k])/(x[k]-y[k]) for a,b in zip(x,y))
                assert not w[k]
                W.add(w)
        V=W
    full={tuple(x[n+(i+j)%n] for j in range(n)) for x in V for i in range(n)}
    reps=sorted({min(tuple(p[(i+s*j)%n] for j in range(n))
                      for i in range(n) for s in (1,-1)) for p in full})
    assert (len(full),len(reps))=={7:(92,12),9:(355,31)}[n]
    print("cycle, vertices, orbits",n,len(full),len(reps))
    return reps

def shift(a,x):
    return tuple(sum(comb(j,i)*a[j]*x**(j-i) for j in range(i,len(a)))
                 for i in range(len(a)))

@lru_cache(None)
def quartic(poly,t,sense):
    a,b,c,d,e=poly
    p=a+2*t,b+4*t,c,d,e
    assert e>0
    l=Q(-1,2) if sense==1 else Q(-33,20)
    r=Q(-1,2) if sense==-1 else Q(20)
    if sense!=-1:assert min(shift(p,r)[1:])>=0
    def branch(l,r,depth=0):
        assert depth<70
        m=(l+r)/2
        h=(r-l)/2
        s=shift(p,m)
        rate=sum(i*abs(s[i])*h**(i-1) for i in (2,3,4))
        if abs(s[1])>=rate:
            # derivative keeps its sign
            z=l if s[1]>=0 else r
            return sum(v*z**i for i,v in enumerate(p))
        deviation=sum(abs(s[i])*h**i for i in (1,2,3,4))
        if deviation*10**7<1:
            return s[0]-deviation
        return min(branch(l,m,depth+1),branch(m,r,depth+1))
    return branch(l,r)

def weights(n):
    base=(5,3,1,0,0,0,0,1,3) if n==9 else (2,1,0,0,0,0,1)
    return [Q(x,sum(base)) for x in base]

def support(n,rows,coef,L,reps):
    p,q,r=coef[:5],(0,0,*coef[5:8]),(0,0,*coef[8:])
    assert len(rows)==len(reps)+1
    worst=L
    for i,row in enumerate(rows):
        bad=i==len(reps)
        v=reps[i] if not bad else (0,)*n
        t,*u=[Q(x,100000) for x in row]
        assert len(u)==n
        val=quartic(p,t,-1 if bad else 1)
        for j in range(n):
            a=v[j]-t-sum(w*u[(j-k)%n] for k,w in enumerate(weights(n)))
            val+=(quartic(q,a,0)+quartic(r,u[j],0))/n
        val-=L*bad
        assert val>Q("0.00148"),(n,L,i,val)
        worst=min(worst,val)
    print("L, lower margin (millionths)",L,int(worst*10**6))

def matchings(indices):
    if not indices:
        yield ()
    else:
        for i in range(1,len(indices)):
            left=indices[1:i]+indices[i+1:]
            for tail in matchings(left):
                yield ((indices[0],indices[i]),)+tail

def parts(p,q):
    # Each connected component is an alternating cycle of the two pairings.
    labels=list(range(2*len(p)))
    for a,b in p+q:
        x,y=labels[a],labels[b]
        labels=[x if z==y else z for z in labels]
    return tuple(sorted(labels.count(z)//2 for z in set(labels)))

@lru_cache(None)
def gram(k):
    ref=tuple((2*i,2*i+1) for i in range(k))
    groups={}
    for p in matchings(tuple(range(2*k))):
        groups.setdefault(parts(ref,p),[]).append(p)
    assert sum(map(len,groups.values()))==prod(range(1,2*k,2))
    tab=[[sum(24**len(parts(rows[0],p)) for p in cols)
          for cols in groups.values()] for rows in groups.values()]
    return groups,tab

def contraction(k,mom):
    # Express the orthogonal projection of B^tensor k in pairings.
    groups,tab=gram(k)
    a=[list(map(Q,row))+[prod(mom[i] for i in t)] for t,row in zip(groups,tab)]
    for j in range(len(a)):
        a[j]=[x/a[j][j] for x in a[j]]
        for i in range(len(a)):
            if i!=j:
                a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
    c=[z[-1] for z in a]
    assert all(sum(x*y for x,y in zip(row,c))==prod(mom[i] for i in t)
               for t,row in zip(groups,tab))
    return {t:x*len(groups[t]) for t,x in zip(groups,c) if 1 not in t}

def powers(w):
    # Model y_j by e_j-e_(j+1). Use tr of the 24-by-24 matrix directly.
    n=len(w)
    a=[[Q(-int(i==j),12) for j in range(24)] for i in range(24)]
    for i,v in enumerate(w):
        j=(i+1)%n
        a[i][i]+=v
        a[j][j]+=v
        a[i][j]-=v
        a[j][i]-=v
    links=[[(j,x) for j,x in enumerate(r) if x] for r in a]
    current=a
    m=[Q(24)]
    for q in range(1,5):
        m.append(sum(current[i][i] for i in range(24)))
        if q<4:
            current=[[sum(x*current[i][j] for i,x in r)
                      for j in range(24)] for r in links]
    assert m[1]==0
    return m

@lru_cache(None)
def moments(n):
    return [[contraction(j,m) for j in (2,3,4)] for m in
            map(powers,([Q(1,n)]*n,[Q(1)]+[Q(0)]*(n-1),weights(n)))]

def coefficients(n,poly):
    a=poly[0]
    b=c=d=e=Q(0)
    for i,(m2,m3,m4) in enumerate(moments(n)):
        u,v,w=poly[2+3*i:5+3*i]
        b+=u*312*m2[2,]/16
        c+=w*312**2*m4[2,2]/256
        d+=v*7*312*m3[3,]/64
        e+=w*312*m4[4,]/256
    return tuple(Q(24,n-1)*z for z in (a,b,c,d,e))

S=Q("34.6")
def spectrum(K):
    a=(K,S-K)+(Q(0),)*4+(Q("-.1"),)+(Q("-1.5"),)*12+(Q("-3.3"),)*5
    assert len(a)==24 and a==tuple(sorted(a,reverse=True)) and sum(a)==0
    return a

def projection():
    a=spectrum(Q("34.4"))
    assert all(sum((-x)**j for x in a if x<0)<cap
               for j,cap in ((2,82),(3,221),(4,654)))
    for k in range(1,24):
        s=sum(a[:k])
        assert s==min(Q("34.4") if k==1 else S,45-Q(3,2)*k,Q("3.3")*(24-k))
        m=[Q(1)]
        for j in range(5):m.append(m[-1]*Q(k+2*j,24+2*j))
        u,v,w,x,y=[(1-s/(24-k))*m[j]+24*s*m[j+1]/(k*(24-k))
                   for j in range(5)]
        assert u*w*y+2*v*w*x-v*v*y-u*x*x-w**3<0
    # The middle tangent in Appendix C suffices on its own.
    c,d=Q(".164"),Q(".020")
    E=4-2*c-46*d+d*d
    B=2*d-d*d-E/21
    A=2*c-c*c-B
    assert min(A,E)>0
    for T in (0,Q(".735")):
        assert c*c+22*d*d-B*T < A*(Q(".092")+7*T/30)
    assert 24/Q(".735")>32
    assert Q(".184")*56+Q("12.5")<23
    for J in (32,56):
        det=prod(1+(x+1)/J for x in spectrum(Q(23)))
        assert det>(Q("1.616") if J==32 else Q("1.389"))>Q(400,289)
        print("determinant at J, lower bound (millionths)",J,int(det*10**6))

def compare(m,L):
    a,b,c,d,e=m
    assert b>0 and c>0 and d<0 and e>0
    if L==10:
        left,right=(56,Q(23),Q("7.086")),(94,Q("29.8"),Q("9.841"))
    else:
        assert L==18
        left,right=(94,Q("29.8"),Q("13.622")),(119,Q("34.4"),Q("16.642"))
    def M(K):return K*K+(S-K)**2
    def H(K):return d/7+e*K
    def q(K):return c/312+H(K)/S
    l,r=left[1],right[1]
    assert l>S/2 and q(l)<q(r)<0
    derivative=b+164*c/312+2*q(l)*M(r)
    second=4*derivative+2*q(l)*(4*r-2*S)**2
    assert derivative>2 and second>1
    print("L, derivative tests (thousandths)",L,int(1000*derivative),int(1000*second))
    for J,K,upper in (left,right):
        assert Q(".184")*J+Q("12.5")<=K
        U=(M(K)+82)/312
        cost=a+U*(b+c*U)+(H(K)*M(K)**2/S-d*221/7+654*e)/312
        rhs=min(L,Q(2*(J-23),9))
        print("J, upper cost (millionths), RHS",J,1+int(10**6*cost),rhs)
        assert cost<upper<rhs,(J,cost,upper,rhs)

def run():
    projection()
    for n in (7,9):
        reps=vertices(n)
        expected = ("3","3.8","4.9","6.1") if n==7 else ("5","6.75","10","18")
        assert [Q(c[0]) for c in CERTS[n]] == list(map(Q,expected))
        for name,cc,rows in CERTS[n]:
            L=Q(name)
            assert len(cc)==11
            poly=tuple(Q(v,100000) for v in cc)
            support(n,rows,poly,L,reps)
            m=coefficients(n,poly)
            if n==9 and L in (10,18):
                compare(m,L)
    print("Second rigidity calculation passed")

if __name__=="__main__":
    run()
