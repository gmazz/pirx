import re, glob, os, subprocess, tempfile
import flatten
PRE = '''type List a := Nil | Cons a (List a)
lists_length (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons _ t => 1 + lists_length t
lists_rev_acc (xs: List a, acc: List a) : List a :=
  match xs:
    Nil => acc
    Cons h t => lists_rev_acc t (Cons h acc)
lists_rev (xs: List a) : List a := lists_rev_acc xs Nil
lists_append (xs: List a, ys: List a) : List a :=
  match xs:
    Nil => ys
    Cons h t => Cons h (lists_append t ys)
lists_range_n (lo: nat, n: nat) : List nat :=
  match n:
    0 => Nil
    k + 1 => Cons lo (lists_range_n (lo + 1) k)
lists_range (lo: nat, hi: nat) : List nat := lists_range_n lo (hi - lo)
lists_map (f: a -> b, xs: List a) : List b :=
  match xs:
    Nil => Nil
    Cons h t => Cons (f h) (lists_map f t)
lists_fold (f: (b, a) -> b, init: b, xs: List a) : b :=
  match xs:
    Nil => init
    Cons h t => lists_fold f (f init h) t
lists_head (xs: List a) : Option a :=
  match xs:
    Nil => None
    Cons h _ => Some h
lists_take (n: nat, xs: List a) : List a :=
  match n:
    0 => Nil
    k + 1 =>
      match xs:
        Nil => Nil
        Cons h t => Cons h (lists_take k t)
options_or_else (d: a, o: Option a) : a :=
  match o:
    Some x => x
    None => d
options_map (f: a -> b, o: Option a) : Option b :=
  match o:
    Some x => Some (f x)
    None => None
options_is_some (o: Option a) : bool :=
  match o:
    Some _ => true
    None => false
results_or_else (d: a, r: Result err a) : a :=
  match r:
    Ok x => x
    Err _ => d
results_ok (r: Result err a) : Option a :=
  match r:
    Ok x => Some x
    Err _ => None
results_map (f: a -> b, r: Result err a) : Result err b :=
  match r:
    Ok x => Ok (f x)
    Err er => Err er
results_is_err (r: Result err a) : bool :=
  match r:
    Ok _ => false
    Err _ => true
results_is_ok (r: Result err a) : bool :=
  match r:
    Ok _ => true
    Err _ => false
'''
def run(f):
    s=open(f).read()
    if not re.search(r'\b(lists|options|results)\.',s) and not re.search(r'\bcore\.',s): return None
    if 'maps.' in s or 'strings.' in s or 'Map' in s: return 'SKIP maps/strings'
    t=flatten.flat(f)
    t=re.sub(r'\bcore\.(lists|options|results)\.(\w+)',r'\1_\2',t)
    t=re.sub(r'\b(lists|options|results)\.(\w+)',r'\1_\2',t)
    for m in re.finditer(r'^use core\.(\w+) as (\w+)',s,re.M):
        t=re.sub(r'\b'+m.group(2)+r'\.(\w+)',m.group(1)+r'_\1',t)
    t=PRE+t
    tf=tempfile.mktemp(suffix='.px'); open(tf,'w').write(t)
    r=subprocess.run([flatten.S,'elab',tf],capture_output=True,text=True)
    os.remove(tf)
    return r.returncode, r.stderr.strip().replace(tf,'')[:140]
def main():
  for f in sorted(glob.glob(flatten.T+'/elab/accept/*.px')+glob.glob(flatten.T+'/run/accept/*.px')):
      r=run(f)
      if r and r!=(0,''): print(os.path.basename(f), r)

if __name__=='__main__': main()
