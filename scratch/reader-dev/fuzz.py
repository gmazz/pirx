import random, subprocess, sys
toks = ['x','f','A','_','1','0.5','"s"',"'a'",'(',')','[',']','{','}',':',':=',':=','+','-','*','..','|>','|@','=','<','<=','->','=>',',',';',';;','.','?','~','~@',"'(",'#','|',
 'if','then','else','fn','match','with','do','by','loop','when','where','let','var','type','record','distinct','trait','impl','extern','macro','use','pub','partial','deriving','not','and','cast','defer','\n','\n  ','\n    ','\n',' ','']
random.seed(int(sys.argv[1]))
bad = 0; ok = 0
for it in range(int(sys.argv[2])):
    n = random.randint(1, 40)
    src = ''
    for _ in range(n):
        src += random.choice(toks) + random.choice([' ', ' ', ''])
    open('fz.px','w').write(src + '\n')
    try:
        r = subprocess.run(['../../.lake/build/bin/pirx','read','fz.px'], capture_output=True, timeout=5)
    except subprocess.TimeoutExpired:
        print('TIMEOUT', repr(src)); bad += 1; continue
    if r.returncode == 0: ok += 1
    if r.returncode not in (0,1) or (r.returncode == 1 and b': error: ' not in r.stderr):
        print('BAD', r.returncode, repr(src), r.stderr[:200]); bad += 1
print('bad', bad, 'accepted', ok)
