import helpers, subprocess, os, tempfile
S='/Users/gio/Projects/pirx/scratch/bin/pirx-stable'
seen={}
for t,fs in helpers.TREES.items():
    for p,s in fs.items(): seen[p]=s
for p,s in sorted(seen.items()):
    d=tempfile.mkdtemp(dir='/tmp') if False else tempfile.mkdtemp()
    f=os.path.join(d,'x.px'); open(f,'w').write(s)
    r=subprocess.run([S,'elab',f],capture_output=True,text=True)
    print(p, r.returncode, (r.stdout+r.stderr).replace(f,'x.px').strip().split('\n')[-1][:150] if r.returncode or 'warning' in r.stderr else '')
