"""Compare every relevant old lift count against mod-four reconstruction.
The checks on these imports are deliberately separate from audit_lifts.py.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_lifts as direct
import audit_unreduced as adjacent
import verify_finite as primary
import crosscheck_finite as other
import review_groups as review


def run(p):
    c=Counter()
    altered={}
    delta={}
    for n in direct.profiles(p):
        c['shapes']+=1
        zero=(0,)*len(n)
        # Include the profiles excluded by the zero word.
        zero_works=all(7*s>=32*p*p for k,s in direct.layers(p,n,zero,0))
        for x in product(*(range(v+1) for v in n)):
            w=sum(x)
            if w%2:continue
            c['even-weight vectors']+=1
            P={k:direct.enumerate_layers(p,n,x,k) for k in range(1,p)}
            for k,item in P.items():
                assert adjacent.both(p,n,x,k)==item
                c['nearest and adjacent pairs']+=1
            if p==7:
                m=direct.rotated(n)
                z=direct.rotated(x)
                change=(x[1]+x[2])%2
                for t in range(1,4):
                    q=direct.enumerate_layers(p,m,z,t)
                    assert all(q[h^change]==P[(2*t)%7][h] for h in (0,1))
                    if change and q!=P[(2*t)%7] and (w>=8 or x==zero):
                        c['incorrectly keeping h changes counts']+=1
                        altered.setdefault('rotation',(n,x,t,q,P[(2*t)%7]))
            for k in range(1,(p+1)//2):
                assert P[k]==P[p-k]
                c['sign pairs']+=1
                chk=review.all_lifts(p,n,x,k)
                for h in (0,1):
                    a=P[k][h]
                    assert chk[h]=={(k,s):u for s,u in a.items()}
                    if w<8 and (x!=zero or h):continue
                    c['permitted tests']+=1
                    if not a:c['no short layers']+=1
                    if a!=P[k][1-h]:
                        c['parity matters']+=1
                        if x!=zero:altered.setdefault('h',(n,x,h,k,P[k]))
                    too_short=any(7*s<32*p*p for s in a)
                    b=other.layers(p,n,x,h,k)
                    assert (b is None)==too_short
                    if too_short:c['below min']+=1
                    else:assert b==a
                    if p==3:
                        d,v=primary.profile(n[1],x[0],x[1],h)
                        assert (7*d<32*p*p)==too_short
                        if a:assert d==min(a)
                        else:assert 5*d>=36*p*p
                    else:
                        v=primary.mass(n,x,h,k)
                        assert (v is None)==too_short
                    if v is not None:
                        assert all(0<=u<=a.get(s,0) for s,u in v.items()),(n,x,h,k,v,a)
                    if too_short:continue
                    c['comparable']+=1
                    diff=sum(a.values())-sum(v.values())
                    c['unselected lifts']+=diff
                    if diff:
                        c['strict subsets']+=1
                        valid=zero_works and all(7*s>=32*p*p for t,s in direct.layers(p,n,x,h))
                        if valid:c['strict with all minima']+=1
                        delta.setdefault(bool(valid),(n,x,h,k,dict(v),a))
        review.all_lifts.cache_clear()
    assert c['nearest and adjacent pairs']==2*c['sign pairs']
    assert c['shapes']==(325 if p==7 else 24)
    assert c['permitted tests']==(2280 if p==3 else 292917)
    assert c['strict subsets']==(3 if p==3 else 8814)
    assert c['comparable']==(2036 if p==3 else 264063)
    assert c['below min']==(244 if p==3 else 28854)
    if p==7:assert c['incorrectly keeping h changes counts']==35368
    print('p',p,dict(c))
    print('Deliberate parity and rotation errors',altered)
    print('Strict subsets (all minima pass?)',delta)



def fault_examples():
    # Omitting a simultaneous triple flip is conservative. Changing h
    # during cyclic normalization in the wrong way need not be.
    a=(2,22)
    assert primary.profile(22,0,22,0)==(46,{46:22})
    assert direct.layers(3,a,(0,22),0)=={(1,46):22,(1,58):4}
    n=(2,8,14)
    x=(0,1,11)
    assert primary.mass(n,x,1,1)=={276:3,332:7}
    assert direct.enumerate_layers(7,n,x,1)[1]=={276:3,332:8}
    base=[2]*2+[4]*7+[-3]+[6]*3+[-1]*11
    y=[-8 if t==6 else t for t in base]
    assert sum(t*t for t in base)==248 and sum(base)%4==0
    assert sum(t*t for t in y)==332 and sum(y)%4==2
    x=(1,0,7)
    r=direct.rotated(n)
    z=direct.rotated(x)
    assert direct.layers(7,n,x,0)=={(3,244):1}
    assert direct.layers(7,r,z,1)=={(2,244):1}
    assert direct.layers(7,r,z,0)=={(2,272):1,(2,328):7}
    print('Two strict subsets and a wrong rotation label detected.')


if __name__=="__main__":
    fault_examples()
    run(3)
    run(7)
    print("Every new and old count compatible. No false exclusion at the lower cutoff.")
