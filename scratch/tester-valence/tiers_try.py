from model import *
import time,sys
sh=seed_shelf()
names=list(GOALS.keys())
print(len(names), names)
gs=[(n,goal(n)) for n in names]
t=time.time()
sh2,reps=run(int(sys.argv[1]),gs[:23],sh)
for n,st,o,adm in reps:
    print(n,o[0],o[2] if o[0]=='found' else '',o[3] if o[0]=='found' else o[1],adm,'; '.join(o[4]) if o[0]=='found' else '')
print(time.time()-t)
