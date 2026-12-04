from gen_core import *
ALLK = ['run/accept', 'run/reject', 'run/limit', 'elab/accept', 'elab/reject']
def data_all(rel, content, kinds=ALLK):
    for k in kinds: data(k, rel, content)

SHELF_DOC = '''-- shelf of the worked example
(inductive Nat () () Type (Nat.zero Nat) (Nat.succ (-> Nat Nat)))
(inductive Eq (u) ((A (sort u)) (a A)) (-> A Prop) (Eq.refl ((@ Eq u) A a a)))
(def add () (-> Nat (-> Nat Nat))
  (fn (m Nat) (fn (n Nat)
    ((@ Nat.rec 1) (fn (k Nat) Nat) m (fn (k Nat) (fn (r Nat) (Nat.succ r))) n))))
'''
NAT = '''(inductive Nat () () Type (Nat.zero Nat) (Nat.succ (-> Nat Nat)))
(inductive Eq (u) ((A (sort u)) (a A)) (-> A Prop) (Eq.refl ((@ Eq u) A a a)))
(def add () (-> Nat (-> Nat Nat))
  (fn (m Nat) (fn (n Nat)
    ((@ Nat.rec 1) (fn (k Nat) Nat) m (fn (k Nat) (fn (r Nat) (Nat.succ r))) n))))
'''
RICH = open('/Users/gio/Projects/pirx/Tests/kernel-r5/run/accept/kerdata/rich.pk').read() if os.path.exists('/Users/gio/Projects/pirx/Tests/kernel-r5/run/accept/kerdata/rich.pk') else None
