import os, subprocess, glob
S='/Users/gio/Projects/pirx/scratch/bin/pirx-stable'
T='/Users/gio/Projects/pirx/Tests/modules-r4'
bad=0
for f in sorted(glob.glob(T+'/**/*.px', recursive=True)):
    r=subprocess.run([S,'read',f],capture_output=True,text=True)
    if r.returncode: print('READ FAIL',f.replace(T,''),r.stderr.strip()[:100]); bad+=1
print('read done',bad)
for kind in ['elab/accept','elab/warn','run/accept','run/limit','elab/reject','run/reject']:
    for f in sorted(glob.glob(T+'/'+kind+'/*.px')):
        r=subprocess.run([S,'resolve',f],capture_output=True,text=True)
        msg=(r.stderr).strip().split('\n')[0] if r.returncode else ''
        print(kind.split('/')[1][:3], 'OK ' if r.returncode==0 else 'ERR', os.path.basename(f)[:-3], msg.replace(f,'').replace(T,'')[:110])
