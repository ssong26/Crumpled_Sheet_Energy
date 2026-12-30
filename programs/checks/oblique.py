"""Condition (N) over three generations of holes along random branches (150 digits, float check, not part of the proof).
At each hole the tilt l is the best of 6 sampled values.  min_dir = smallest long component of all new creases
(|alpha| for a<=1, |beta| for a>=1); it must stay bounded as a -> 0 or infinity.  span = axial variation of the hole boundary / (rho |E|)."""
import random
from shear_check import *
nm,seed=sys.argv[1],int(sys.argv[2])
def mind(new,l,t,th):
    k=0 if t<=l else 1;v=[abs(s[k]) for g in new for s in scaled(g,l,t,th)]
    return float(min(x for x in v if x>mpf(10)**-70))   # exact zeros: folds parallel to a transverse crease (allowed by (N))
for a in(('1e-3','1e-7','1e-11') if nm!='Miura' else ('1e3','1e7','1e11')):
    rnd=random.Random(seed);G,l,t,th=start(base(nm),mpf(a),.05);out=[]
    for rho in('1e-4','1e-14','1e-44'):
        best=None
        for i in range(6):
            sh=(rnd.uniform(-.4,.4),rnd.uniform(-.4,.4));r=punch(G,l,t,th,mpf(rho),4,sh)
            if r and r['star']:
                m=mind(r['new'],l,t,th)
                if best is None or m>best[0]:best=(m,r)
        if best is None:out.append('FAIL');break
        m,r=best;out.append('%.2e/%.1e'%(m,max(x[1] for x in r['info'])));G=r['new'][rnd.randrange(1,len(r['new']))]
    print(nm,seed,'a',a,'min_dir/span per generation:',*out,flush=True)
