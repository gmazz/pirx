import re, glob, os, subprocess, tempfile
import flatten, flatcore
for f in sorted(glob.glob(flatten.T+'/run/accept/*.px')):
    s=open(f).read(); want=open(f[:-3]+'.out').read()
    t=flatten.flat(f)
    if re.search(r'\b(lists|options|results)\.',s):
        if 'maps.' in s or 'strings.' in s or 'Map' in s: print('SKIP',os.path.basename(f)); continue
        t=re.sub(r'\b(lists|options|results)\.(\w+)',r'\1_\2',t)
        t=flatcore.PRE+t
    elif 'strings.' in s or 'maps.' in s: print('SKIP',os.path.basename(f)); continue
    tf=tempfile.mktemp(suffix='.px'); open(tf,'w').write(t)
    r=subprocess.run([flatten.S,'run',tf],capture_output=True,text=True,timeout=120)
    os.remove(tf)
    if r.returncode!=0: print('ERR',os.path.basename(f),r.stderr.strip().replace(tf,'')[:120]); continue
    print('OK ' if r.stdout==want else 'DIFF', os.path.basename(f), '' if r.stdout==want else (repr(r.stdout),repr(want)))
