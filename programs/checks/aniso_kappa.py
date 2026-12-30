import sys
from aniso_hole import *
print('kappa sweep, rho=1e-7: min force on Gamma, N * min force on the fan creases; last two lines: wrong order kappa=1e-4, rho=1e-3')
for nm in('Miura','P0','P1','B1','B2'):
    for a in('1e-6','1','1e6'):
        o=[]
        for N in(4,16):
            for k in('1e-1','1e-2','1e-3'):r=run(nm,mpf(a),.05,mpf('1e-7'),N,mpf(k));o.append((N,k,'%.1e'%r['gamma'],'%.1e'%r['fan'],r['tip'],r['edge']))
        print(nm,a,o,flush=True)
for nm in('Miura','B2'):r=run(nm,mpf(1),.05,mpf('1e-3'),8,mpf('1e-4'));print('wrong order',nm,'%.1e'%r['gamma'],'%.1e'%r['fan'])
for a in('1','1e-3'):
    a=mpf(a);th=mpf('.05');G=[unit([x,a*y,th*a*(abs(x)+abs(y))]) for x,y in((1,0),(0,1),(-1,0),(0,-1))];print('W=|X|+|Y|, a=',a,': (2pi - angle sum)/(theta^2 a) =',mp.nstr(-paper(G)[1]/(th**2*a),6))
