import re, os, sys, glob, subprocess, tempfile
S='/Users/gio/Projects/pirx/scratch/bin/pirx-stable'
T='/Users/gio/Projects/pirx/Tests/modules-r4'
USE=re.compile(r'^use\s+([\w.]+)(?:\s+as\s+(\w+)|\s*\(([^)]*)\))?\s*$')
def load(root_dir, path, seen, out):
    src=open(path).read()
    body=[]
    quals=[]
    for line in src.split('\n'):
        m=USE.match(line)
        if m:
            P,a,names=m.groups()
            if P.startswith('core'): quals.append(('core',P,a)); continue
            f=os.path.join(root_dir,P.replace('.','/')+'.px')
            if P not in seen:
                seen.add(P)
                load(root_dir,f,seen,out)
            quals.append(('mod',P,a))
        else: body.append(line)
    text='\n'.join(body)
    for kind,P,a in quals:
        if kind=='mod':
            text=re.sub(r'(?<![\w.])'+re.escape(P)+r'\.(?=[A-Za-z_])','',text)
            if a: text=re.sub(r'(?<![\w.])'+re.escape(a)+r'\.(?=[A-Za-z_])','',text)
    out.append(text)
def flat(root):
    d=os.path.dirname(root); out=[]
    load(d,root,set(),out)
    return '\n'.join(out)
if __name__=='__main__':
    for f in sorted(glob.glob(T+'/elab/accept/*.px')+glob.glob(T+'/run/accept/*.px')):
        s=open(f).read()
        if re.search(r'\b(lists|maps|options|results|strings|Cons|Nil|core)\b|\bMap\b|\bList\b',s) and 'mylist' not in s: 
            pass
        try: t=flat(f)
        except Exception as e: print('SKIPLOAD',os.path.basename(f),e); continue
        tf=tempfile.mktemp(suffix='.px'); open(tf,'w').write(t)
        r=subprocess.run([S,'elab',tf],capture_output=True,text=True)
        if r.returncode:
            print('FAIL',f.replace(T,''),r.stderr.strip().replace(tf,'flat')[:120])
        os.remove(tf)
