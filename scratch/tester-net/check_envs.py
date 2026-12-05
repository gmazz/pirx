"""Every environment used by the lower cases must be accepted by the kernel."""
import subprocess, os, tempfile, sys
import gen_lower as g
HERE = os.path.dirname(os.path.abspath(__file__))
bad = 0
for name in dir(g):
    if name.startswith('SP_'):
        sp = getattr(g, name)
        with tempfile.NamedTemporaryFile('w', suffix='.pk', delete=False, dir=HERE) as f:
            f.write(sp.text() + '\n'); path = f.name
        r = subprocess.run([os.path.join(HERE, '../../.lake/build/bin/pirx'), 'kernel', path], capture_output=True, text=True)
        os.unlink(path)
        print(name, 'ok' if r.returncode == 0 else 'REJECTED ' + r.stderr[:300])
        bad += r.returncode != 0
sys.exit(bad)
