import re, glob, os, subprocess, tempfile
import flatten, flatcore
for f in sorted(glob.glob(flatten.T+'/elab/reject/*.px')):
    s=open(f).read()
    try: t=flatten.flat(f)
    except Exception as e: print('LOADERR',os.path.basename(f)); continue
    core=bool(re.search(r'\b(lists|options|results)\.',s))
    if 'maps.' in s or 'strings.' in s: continue
    if core:
        t=re.sub(r'\b(lists|options|results)\.(\w+)',r'\1_\2',t); t=flatcore.PRE+t
    tf=tempfile.mktemp(suffix='.px'); open(tf,'w').write(t)
    r=subprocess.run([flatten.S,'elab',tf],capture_output=True,text=True)
    os.remove(tf)
    print('rejects' if r.returncode else 'PASSES ', os.path.basename(f)[:-3], r.stderr.strip().replace(tf,'')[:80] if r.returncode else '')
