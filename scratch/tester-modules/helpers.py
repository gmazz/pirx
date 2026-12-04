# Shared helper trees. TREES: tree name -> {relative path: source}
TREES = {}

TREES['geo'] = {
'modgeo/shapes.px': '''-- helper: the contract example, geo/shapes.px
pub type Shape := Circle (r: i64) | Rect (w: i64, h: i64)
pub Size := record { w: i64, h: i64 := 1 }
pub Meters := distinct i64
pub area (s: Shape) : i64 :=
  match s:
    Circle r => 3 * r * r
    Rect w h => w * h
scale : i64 := 2
pub double (x: i64) : i64 := x * scale
helper (x: i64) : i64 := x
''',
'modgeo/more.px': '''-- helper: the contract example, geo/more.px
use modgeo.shapes
pub total (a: Shape, b: Shape) : i64 := area a + area b
helper (x: i64) : i64 := x + 1
pub bump (x: i64) : i64 := helper x
''',
}

TREES['arith'] = {
'modlib/arith.px': '''-- helper: public and private definitions
pub inc (x: i64) : i64 := x + 1
pub twice (x: i64) : i64 := inc (inc x)
pub limit : i64 := 100
hidden_k : i64 := 7
pub addk (x: i64) : i64 := x + hidden_k
secret (x: i64) : i64 := x + 1000
pub use_secret (x: i64) : i64 := secret x
''',
}
TREES['arith2'] = {
'modlib/arith2.px': '''-- helper: a second module with an inc of its own
pub inc (x: i64) : i64 := x + 10
pub dec (x: i64) : i64 := x - 1
''',
}
TREES['types'] = {
'modlib/types.px': '''-- helper: one public type of each kind
pub type Color := Red | Green | Blue
pub Point := record { x: i64, y: i64 := 0 }
pub Id := distinct i64
pub Pair := (i64, i64)
pub type Tree a := Leaf | Node (Tree a) a (Tree a)
pub color_code (c: Color) : i64 :=
  match c:
    Red => 0
    Green => 1
    Blue => 2
pub mkpoint (a: i64, b: i64) : Point := {x := a, y := b}
pub swap (p: Pair) : Pair :=
  match p:
    (a, b) => (b, a)
pub depth (t: Tree i64) : nat :=
  match t:
    Leaf => 0
    Node l v r => 1 + depth l + depth r
pub mkid (n: i64) : Id := cast Id n
pub unid (d: Id) : i64 := cast i64 d
''',
}
TREES['shape2'] = {
'modlib/shape2.px': '''-- helper: another type called Shape
pub type Shape := Dot | Line (len: i64)
pub shape_len (s: Shape) : i64 :=
  match s:
    Dot => 0
    Line n => n
''',
}
TREES['shape3'] = {
'modlib/shape3.px': '''-- helper: a type called Shape, written like the one in modlib.shape2
pub type Shape := Dot | Line (len: i64)
pub shape_len3 (s: Shape) : i64 :=
  match s:
    Dot => 0
    Line n => n
''',
}
TREES['color2'] = {
'modlib/color2.px': '''-- helper: a constructor named Red, as in modlib.types
pub type Warm := Red | Orange
pub warm_code (w: Warm) : i64 :=
  match w:
    Red => 10
    Orange => 11
''',
}
TREES['part'] = {
'modlib/part.px': '''-- helper: public partial definitions
pub partial spin (x: i64) : i64 := spin x
pub partial countdown (n: i64) : i64 := if n <= 0 then 0 else countdown (n - 1)
pub partial sum_to (n: nat, acc: nat := 0) : nat := if n == 0 then acc else sum_to (n - 1) (acc + n)
''',
}
TREES['hidden'] = {
'modlib/hidden.px': '''-- helper: public definitions that mention private types
type Secret := Mk (n: i64)
PRec := record { a: i64 }
Dist := distinct i64
Al := (i64, i64)
type Mode := Fast | Slow
partial pspin (x: i64) : i64 := pspin x
secret_k : i64 := 7
pub mk (n: i64) : Secret := Mk n
pub reveal (s: Secret) : i64 :=
  match s:
    Mk n => n
pub bump (s: Secret) : Secret := Mk (reveal s + 1)
pub mkrec (a: i64) : PRec := {a := a}
pub reca (r: PRec) : i64 := r.a
pub mkd (n: i64) : Dist := cast Dist n
pub und (d: Dist) : i64 := cast i64 d
pub swapal (p: Al) : Al :=
  match p:
    (a, b) => (b, a)
pub fast : Mode := Fast
pub is_fast (m: Mode) : bool :=
  match m:
    Fast => true
    Slow => false
pub call_spin (x: i64) : i64 := pspin x
pub get_k : i64 := secret_k
''',
'modlib/hidden_b.px': '''-- helper: a private type Secret of its own, with the constructor name Mk
type Secret := Mk (n: i64)
pub mk_b (n: i64) : Secret := Mk n
pub reveal_b (s: Secret) : i64 :=
  match s:
    Mk n => n + 100
''',
}
TREES['nested'] = {
'modlib/nested/deep.px': '''-- helper: a module two directories deep
pub deep_value (x: i64) : i64 := x * 3
pub type Flag := On | Off
pub flag_code (f: Flag) : i64 :=
  match f:
    On => 1
    Off => 0
''',
}
TREES['chain'] = {
'modlib/nested/deep.px': TREES['nested']['modlib/nested/deep.px'],
'modlib/chain_a.px': '''-- helper: imports chain_b, which imports modlib.nested.deep
use modlib.chain_b
pub a_val (x: i64) : i64 := b_val x + 1
''',
'modlib/chain_b.px': '''-- helper: imports a module two directories deep
use modlib.nested.deep
pub b_val (x: i64) : i64 := deep_value x + 1
''',
}
TREES['diamond'] = {
'modlib/dbase.px': '''-- helper: the base of a diamond
pub type D := DA | DB (n: i64)
pub dmk (n: i64) : D := DB n
pub dval (d: D) : i64 :=
  match d:
    DA => 0
    DB n => n
''',
'modlib/dleft.px': '''-- helper: left side of a diamond
use modlib.dbase
pub left (n: i64) : D := dmk (n + 1)
''',
'modlib/dright.px': '''-- helper: right side of a diamond
use modlib.dbase
pub right (n: i64) : D := dmk (n * 2)
pub rdval (d: D) : i64 := dval d
''',
}
TREES['mylist'] = {
'modlib/mylist.px': '''-- helper: its own List, with the constructors Nil and Cons
pub type List a := Nil | Cons a (List a)
pub mylen (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons h t => 1 + mylen t
''',
}
TREES['private_only'] = {
'modlib/private_only.px': '''-- helper: nothing public
x1 : i64 := 1
f1 (x: i64) : i64 := x + x1
''',
}
TREES['coreuse'] = {
'modlib/coreuse.px': '''-- helper: uses core names without any use row, and one use row of its own
use core.lists as l
pub count (xs: List i64) : nat := lists.length xs
pub count2 (xs: List i64) : nat := l.length xs
pub sum_list (xs: List i64) : i64 := lists.fold (fn acc x: acc + x) 0 xs
pub firsts (xs: List i64) : Option i64 := lists.head xs
pub rng : List nat := lists.range 0 3
''',
}
TREES['rec'] = {
'modlib/rec.px': '''-- helper: a record type whose field names are x and y
pub Vec := record { x: i64, y: i64 }
pub vlen (v: Vec) : i64 := v.x + v.y
pub origin : Vec := {x := 0, y := 0}
''',
}

TREES['idother'] = {
'modlib/idother.px': '''-- helper: another distinct type called Id
pub Id := distinct i64
pub mkid2 (n: i64) : Id := cast Id n
''',
}
TREES['thm'] = {
'modlib/thm.px': '''-- helper: a public theorem
pub inc_ok : 1 + 1 = 2 := refl
''',
}
TREES['main_helper'] = {
'modmain/h.px': '''-- helper: has a main of its own
pub main : i64 := 5
pub other : i64 := 6
''',
}
TREES['junk'] = {
'modjunk/broken.px': '''-- never imported: has an error
bad : i64 := true
''',
'modjunk/cyc_a.px': '''-- never imported: part of a cycle
use modjunk.cyc_b
pub fa : i64 := 1
''',
'modjunk/cyc_b.px': '''-- never imported: part of a cycle
use modjunk.cyc_a
pub fb : i64 := 2
''',
}
TREES['bad'] = {
'modbad/type_err.px': 'pub f (x: i64) : i64 := x\nbad : i64 := true\n',
'modbad/syntax.px': 'pub g (x: i64 : i64 := 1\n',
'modbad/unknown.px': 'pub f (x: i64) : i64 := x + y\n',
'modbad/refl_false.px': 'pub ok : i64 := 1\nt : 1 = 2 := refl\n',
'modbad/c1.px': 'use modbad.c2\npub c1 (x: i64) : i64 := c2 x\n',
'modbad/c2.px': 'use modbad.c3\npub c2 (x: i64) : i64 := c3 x\n',
'modbad/c3.px': 'pub c3 (x: i64) : i64 := x == x\n',
'modbad/nonexh.px': '''type T := A | B
pub f (t: T) : i64 :=
  match t:
    A => 1
''',
'modbad/pub_noresult.px': 'pub f (x: i64) := x\n',
'modbad/pub_untyped.px': 'pub k := 1\n',
'modbad/twice.px': 'a : i64 := 1\na : i64 := 2\npub ok : i64 := 3\n',
'modbad/unused_def.px': 'pub ok : i64 := 1\nunused : i64 := true\n',
'modbad/peek.px': 'use modlib.arith\npub peek (x: i64) : i64 := secret x\n',
'modbad/nomember.px': 'use modlib.arith (nope)\npub z : i64 := 1\n',
'modbad/missing_import.px': 'use modbad.zzz\npub z : i64 := 1\n',
'modbad/ambig.px': 'use modlib.arith\nuse modlib.arith2\npub f (x: i64) : i64 := inc x\n',
'modbad/ctor.px': 'use modlib.hidden\npub f (n: i64) : i64 := reveal (Mk n)\n',
'modbad/refl_partial.px': 'use modlib.part\nt : countdown 0 = 0 := refl\npub z : i64 := 1\n',
'modbad/ok1.px': 'pub fine (x: i64) : i64 := x\n',
'modbad/hole.px': 'apply (f: i64 -> i64, x: i64) := f x\nt : apply (_ * 2) 21 = 43 := refl\npub z : i64 := 1\n',
}
TREES['warn'] = {
'modwarn/arm.px': '''-- helper: an arm that is never reached
pub f (b: bool) : i64 :=
  match b:
    true => 1
    false => 2
    _ => 3
pub g (x: i64) : i64 := x + 1
''',
'modwarn/arm2.px': '''-- helper: another arm that is never reached
pub h (b: bool) : i64 :=
  match b:
    true => 10
    false => 20
    _ => 30
''',
'modwarn/outer.px': '''-- helper: imports a module that warns
use modwarn.arm
pub k (x: i64) : i64 := g x + f true
''',
'modwarn/clean.px': 'pub c (x: i64) : i64 := x\n',
}
TREES['cyc'] = {
'modcyc/self.px': 'use modcyc.self\npub s : i64 := 1\n',
'modcyc/a2.px': 'use modcyc.b2\npub fa : i64 := 1\n',
'modcyc/b2.px': 'use modcyc.a2\npub fb : i64 := 2\n',
'modcyc/a3.px': 'use modcyc.b3\npub fa : i64 := 1\n',
'modcyc/b3.px': 'use modcyc.c3\npub fb : i64 := 2\n',
'modcyc/c3.px': 'use modcyc.a3\npub fc : i64 := 3\n',
'modcyc/av.px': 'use modcyc.bv as b\npub fa : i64 := 1\n',
'modcyc/bv.px': 'use modcyc.av as a\npub fb : i64 := 2\n',
'modcyc/ao.px': 'use modcyc.bo (fb)\npub fa : i64 := 1\n',
'modcyc/bo.px': 'use modcyc.ao (fa)\npub fb : i64 := 2\n',
'modcyc/p.px': 'use modcyc.q\npub fp : i64 := 1\n',
'modcyc/q.px': 'use modcyc.p\npub fq : i64 := 2\n',
'modcyc/top.px': 'use modcyc.a2\npub ft : i64 := 0\n',
'modcyc/ok.px': 'pub fok : i64 := 0\n',
'modcyc/g1.px': 'use modcyc.g2\npub g1 : i64 := 0\n',
'modcyc/g2.px': 'use modcyc.g3\npub g2 : i64 := 0\n',
'modcyc/g3.px': 'use modcyc.g4\npub g3 : i64 := 0\n',
'modcyc/g4.px': 'use modcyc.g2\npub g4 : i64 := 0\n',
}
TREES['badrel'] = {
'modbadrel/a.px': '-- sibling import written relative to this directory\nuse b\npub fa : i64 := 1\n',
'modbadrel/b.px': 'pub fb : i64 := 2\n',
}
TREES['missing_in_helper'] = {
'modbadm/a.px': 'use modbadm.zzz\npub fa : i64 := 1\n',
}
for pfx, tag in (('modgeo', 'geo'), ):
    pass
TREES['geo_cyc'] = {
'modgeo_cyc/shapes.px': TREES['geo']['modgeo/shapes.px'].replace('-- helper: the contract example, geo/shapes.px', '-- helper: shapes imports more, which imports shapes') + 'use modgeo_cyc.more\n',
'modgeo_cyc/more.px': TREES['geo']['modgeo/more.px'].replace('modgeo.shapes', 'modgeo_cyc.shapes'),
}
TREES['geo_bad'] = {
'modgeo_bad/shapes.px': TREES['geo']['modgeo/shapes.px'] + 'bad : i64 := true\n',
'modgeo_bad/more.px': TREES['geo']['modgeo/more.px'].replace('modgeo.shapes', 'modgeo_bad.shapes'),
}

TREES['holes'] = {
'modlib/holes.px': '''-- helper: a pub function and a pub theorem whose statement has a hole
pub apply (f: i64 -> i64, x: i64) : i64 := f x
pub t_double : apply (_ * 2) 21 = 42 := refl
''',
}

TREES['runheavy'] = {
'modrun/heavy.px': '''-- helper: a constant that costs three million rounds
partial rounds (n: nat, acc: nat) : nat := if n == 0 then acc else rounds (n - 1) (acc + 1)
pub big : nat := rounds 3000000 0
pub bigs (n: nat) : nat :=
  match n:
    0 => 0
    k + 1 => big + bigs k
''',
'modrun/heavy_a.px': '''-- helper: uses the heavy constant
use modrun.heavy
pub ha : nat := big + 1
''',
'modrun/heavy_b.px': '''-- helper: uses the heavy constant
use modrun.heavy
pub hb : nat := big + 2
''',
}
TREES['runlazy'] = {
'modrun/lazy.px': '''-- helper: a constant that never stops, and one that does
use modlib.part
pub forever : i64 := spin 0
pub fine : i64 := 5
''',
}
TREES['runloop'] = {
'modrun/loop.px': '''-- helper: a partial loop in its own module
pub partial forever (x: i64) : i64 := forever (x + 1)
''',
'modrun/loop_wrap.px': '''-- helper: calls the loop
use modrun.loop
pub wrap (x: i64) : i64 := forever x + 1
''',
}
TREES['runstr'] = {
'modrun/strs.px': '''-- helper: strings built with core
pub greeting (name: str) : str := strings.join " " (Cons "hello" (Cons name Nil))
''',
}
TREES['runbig'] = {
'modrun/big.px': '''-- helper: a long list
pub biglist : List nat := lists.range 0 300000
''',
}
TREES['runconst'] = {
'modrun/ca.px': '''-- helper: a constant
pub ca : i64 := 10
''',
'modrun/cb.px': '''-- helper: a constant built from another module's constant
use modrun.ca
pub cb : i64 := ca * 2
''',
}

TREES['warn']['modwarn/typo.px'] = '''-- helper: a likely typo among auto-bound names
pub g2 (a: Option natoms, b: Option natom) : i64 := 1
'''
