from base import *

USES = ['use lib.shelf as shelf', 'use lib.terms as terms']
SEED = '/Users/gio/Projects/pirx/Tests/valence-r6/accept/lib/seed.pk'
SD = decls(SEED)
PD = decls('/Users/gio/Projects/pirx/Tests/shelf/src/proofs.pk')

NAMES = ['Nat', 'Nat.zero', 'Nat.succ', 'Nat.rec', 'Eq', 'Eq.refl', 'Eq.rec', 'add', 'mul', 'pred', 'cong', 'sym', 'trans',
         'List', 'List.nil', 'List.cons', 'List.rec', 'append', 'length', 'rev']
USABLE = ['cong', 'sym', 'trans']

# Python model of the shelf with sizes from the real seed text
def mseed():
    s = Shelf()
    for nm in NAMES:
        if nm in SD:
            pf = parse(SD[nm][2])
            e = Entry(nm, parse(SD[nm][1]), pf, nm in USABLE, 'Seed', 0, [])
        else:
            e = Entry(nm, C('?'), None, False, 'Seed', 0, [])
        s.entries.append(e)
    return s

SHDEFS = r'''emptysh : shelf.Shelf := {env := seedenv, entries := Nil}
sh0 : shelf.Shelf := results.or_else emptysh (shelf.seed (embed "lib/seed.pk"))
ob (o: shelf.Origin) : str :=
  match o:
    shelf.Seed => "Seed"
    shelf.Found => "Found"
nm (e: shelf.Entry) : str := e.name
nmsof (s: shelf.Shelf) : str := strings.join " " (lists.map nm s.entries)
ustr (xs: List str) : str := cat (Cons "[" (Cons (strings.join " " xs) (Cons "]" Nil)))
fent (o: Option shelf.Entry) : str :=
  match o:
    None => "none"
    Some e => cat (Cons e.name (Cons " origin=" (Cons (ob e.origin) (Cons " usable=" (Cons (bs e.usable) (Cons " cost=" (Cons (ns e.cost) (Cons " size=" (Cons (ns e.size) (Cons " uses=" (Cons (ustr e.uses) (Cons " used_by=" (Cons (ns e.used_by) Nil)))))))))))))
pe (s: shelf.Shelf, text: str) : Term := results.or_else (StrLit "PARSE-ERR") (kernel.parse text s.env)
adm (name: str, st: str, pf: str, cost: nat, s: shelf.Shelf) : shelf.Shelf :=
  results.or_else s (shelf.admit name (pe s st) (pe s pf) cost s)
isok (r: Result str shelf.Shelf) : str := if results.is_ok r then "ok" else "err"
count (s: shelf.Shelf) : str := ns (lists.length s.entries)
sz (t: Term) : nat :=
  match t:
    App f a => 1 + sz f + sz a
    Lam a b => 1 + sz a + sz b
    Pi a b => 1 + sz a + sz b
    Let a v b => 1 + sz a + sz v + sz b
    _ => 1
fnd (name: str, s: shelf.Shelf) : str := fent (shelf.find name s)
'''

def case(name, comment, items, extra='', uses=USES):
    write_test(name, uses, SHDEFS + extra, [i[0] for i in items], [i[1] for i in items], comment, kenv=True)

def L_(label, expr, out): return labeled(label, expr, out)

def fmt_entry(e):
    return '%s origin=%s usable=%s cost=%d size=%d uses=[%s] used_by=%d' % (
        e.name, e.origin, 'true' if e.usable else 'false', e.cost, e.size, ' '.join(e.uses), e.used_by)

M0 = mseed()
def bsx(b): return 'true' if b else 'false'

# ------------------------------------------------------------------ seed
case('shelf_seed_names', 'seed: one Seed entry for each name of kernel.names, in that order',
     [L_('names', 'nmsof sh0', ' '.join(NAMES)),
      L_('count', 'count sh0', str(len(NAMES))),
      L_('same as kernel.names', 'bs (nmsof sh0 == strings.join " " (kernel.names seedenv))', 'true'),
      L_('seed is ok', 'isok (shelf.seed (embed "lib/seed.pk"))', 'ok')])

case('shelf_seed_fields_of_seeds', 'seed entries: origin Seed, cost 0, no uses, used_by 0',
     [L_(e.name, 'fnd "%s" sh0' % e.name,
         '%s origin=Seed usable=%s cost=0 size=%d uses=[] used_by=0' % (e.name, bsx(e.usable), e.size)) for e in M0.entries])

case('shelf_seed_usable_list', 'usable: the usable entries in shelf order; the seed has cong, sym, trans (Theorem kind, no level parameters)',
     [L_('usable', 'ustr (lists.map nm (shelf.usable sh0))', '[cong sym trans]'),
      L_('count', 'ns (lists.length (shelf.usable sh0))', '3'),
      L_('all flagged', 'bs (lists.all (fn (e: shelf.Entry): e.usable) (shelf.usable sh0))', 'true'),
      L_('flagged are listed', 'ns (lists.length (lists.filter (fn (e: shelf.Entry): e.usable) sh0.entries))', '3')])

case('shelf_seed_statements_and_normal', 'statement is the type as given (type_of); normal is the normal form of the statement for usable entries, the statement otherwise',
     [L_(n, 'bs (match shelf.find "%s" sh0: Some e => (match kernel.type_of "%s" seedenv: Some t => kernel.same e.statement t and kernel.same e.normal %s | None => false) | None => false)' % (n, n, ('nfs e.statement' if n in USABLE else 'e.statement')), 'true') for n in NAMES] if False else
     [L_(n, 'chk "%s" sh0' % n, 'true') for n in NAMES],
     extra='''chk (n: str, s: shelf.Shelf) : str :=
  match shelf.find n s:
    None => "false"
    Some e =>
      match kernel.type_of n s.env:
        None => "false"
        Some t => bs (kernel.same e.statement t and kernel.same e.normal (if e.usable then nfm Nil t s.env else t))
''')

case('shelf_seed_proofs', 'proof: the value of definitions and theorems, absent for inductive types and their parts',
     [L_(n, 'prf "%s" sh0' % n, ('some-same-as-value_of' if n in SD else 'none')) for n in NAMES],
     extra='''prf (n: str, s: shelf.Shelf) : str :=
  match shelf.find n s:
    None => "no entry"
    Some e =>
      match e.proof:
        None => "none"
        Some p =>
          match kernel.value_of n s.env:
            Some v => if kernel.same p v then "some-same-as-value_of" else "different"
            None => "some-but-no-value"
''')

case('shelf_seed_sizes', 'size: terms.size of the proof (computed from the seed text by the tester model); 0 without a proof',
     [L_(e.name, 'ns (shsize "%s" sh0)' % e.name, str(e.size)) for e in M0.entries],
     extra='''shsize (n: str, s: shelf.Shelf) : nat :=
  match shelf.find n s:
    None => 9999
    Some e => e.size
''')

case('shelf_seed_size_matches_terms_size', 'size is terms.size of the proof, also checked against an independent count inside the program',
     [L_(e.name, 'bs (szchk "%s" sh0)' % e.name, 'true') for e in M0.entries],
     extra='''szchk (n: str, s: shelf.Shelf) : bool :=
  match shelf.find n s:
    None => false
    Some e =>
      match e.proof:
        None => e.size == 0
        Some p => e.size == sz p and e.size == terms.size p
''')

case('shelf_seed_hashes', 'hash: kernel.hash (App statement proof), or kernel.hash statement without a proof',
     [L_(n, 'bs (hchk "%s" sh0)' % n, 'true') for n in NAMES],
     extra='''hchk (n: str, s: shelf.Shelf) : bool :=
  match shelf.find n s:
    None => false
    Some e =>
      match e.proof:
        None => e.hash == kernel.hash e.statement
        Some p => e.hash == kernel.hash (App e.statement p)
''')

SEED_NAT = '(inductive Nat () () Type (Nat.zero Nat) (Nat.succ (-> Nat Nat)))'
SEED_EQ = '(inductive Eq (u) ((A (sort u)) (a A)) (-> A Prop) (Eq.refl ((@ Eq u) A a a)))'
SEED_KINDS = SEED_NAT + ' ' + SEED_EQ + ' (theorem eq_self (u) (pi (A (sort u)) (pi (a A) ((@ Eq u) A a a))) (fn (A (sort u)) (fn (a A) ((@ Eq.refl u) A a)))) (theorem eq_nat () (pi (n Nat) ((@ Eq 1) Nat n n)) (fn (n Nat) ((@ Eq.refl 1) Nat n))) (axiom ax () (pi (n Nat) ((@ Eq 1) Nat n Nat.zero))) (opaque op () Nat Nat.zero) (def d () Nat Nat.zero)'
def with_seed(text, body):
    return 'sdtext : str := "%s"\nsd : shelf.Shelf := results.or_else emptysh (shelf.seed sdtext)\n' % text

case('shelf_seed_usable_only_theorems_without_levels', 'usable: a Seed entry of kind Theorem without level parameters; not an axiom, opaque, def, or a theorem with level parameters',
     [L_('names', 'nmsof sd', 'Nat Nat.zero Nat.succ Nat.rec Eq Eq.refl Eq.rec eq_self eq_nat ax op d'),
      L_('usable', 'ustr (lists.map nm (shelf.usable sd))', '[eq_nat]'),
      L_('eq_self', 'fnd "eq_self" sd', 'eq_self origin=Seed usable=false cost=0 size=%d uses=[] used_by=0' % size(parse('(fn (A (sort 0)) (fn (a A) ((@ Eq.refl 0) A a)))')) if False else 'eq_self origin=Seed usable=false cost=0 size=9 uses=[] used_by=0'),
      L_('ax', 'fnd "ax" sd', 'ax origin=Seed usable=false cost=0 size=0 uses=[] used_by=0'),
      L_('op', 'fnd "op" sd', 'op origin=Seed usable=false cost=0 size=%d uses=[] used_by=0' % 1),
      L_('d', 'fnd "d" sd', 'd origin=Seed usable=false cost=0 size=1 uses=[] used_by=0'),
      L_('eq_nat', 'fnd "eq_nat" sd', 'eq_nat origin=Seed usable=true cost=0 size=%d uses=[] used_by=0' % size(parse('(fn (n Nat) ((@ Eq.refl 1) Nat n))')))],
     extra=with_seed(SEED_KINDS, ''))

case('shelf_seed_error_is_err', 'seed: an error of the kernel is the Err',
     [L_('garbage', 'isok (shelf.seed "(nonsense")', 'err'),
      L_('unknown command', 'isok (shelf.seed "(frobnicate x)")', 'err'),
      L_('type error', 'isok (shelf.seed "(def d () Nat Nat.zero)")', 'err'),
      L_('good then bad', 'isok (shelf.seed (cat (Cons "%s" (Cons " (def d () Nat Nat.nope)" Nil))))' % SEED_NAT, 'err'),
      L_('good', 'isok (shelf.seed "%s")' % SEED_NAT, 'ok')])

case('shelf_seed_empty_text', 'seed of a text with no declaration: an empty shelf; comments do not count',
     [L_('empty', 'isok (shelf.seed "")', 'ok'),
      L_('count of empty', 'cnt (shelf.seed "")', '0'),
      L_('count of comments', 'cnt (shelf.seed "-- nothing here")', '0'),
      L_('usable of empty', 'cnt2 (shelf.seed "")', '0'),
      L_('count of Nat', 'cnt (shelf.seed "%s")' % SEED_NAT, '4')],
     extra='''cnt (r: Result str shelf.Shelf) : str :=
  match r:
    Ok s => count s
    Err m => "err"
cnt2 (r: Result str shelf.Shelf) : str :=
  match r:
    Ok s => ns (lists.length (shelf.usable s))
    Err m => "err"
''')

case('shelf_seed_env_is_loaded_env', 'the shelf env is the kernel.load of the text: same names, same kinds, same types',
     [L_('names equal', 'bs (strings.join " " (kernel.names sh0.env) == strings.join " " (kernel.names seedenv))', 'true'),
      L_('add is a def', 'bs (isdef "add" sh0.env)', 'true'),
      L_('cong is a theorem', 'bs (isthm "cong" sh0.env)', 'true'),
      L_('add_comm absent', 'bs (options.is_none (kernel.kind "add_comm" sh0.env))', 'true')],
     extra='''isdef (n: str, e: Env) : bool :=
  match kernel.kind n e:
    Some Def => true
    _ => false
isthm (n: str, e: Env) : bool :=
  match kernel.kind n e:
    Some Theorem => true
    _ => false
''')

# ------------------------------------------------------------------ find
case('shelf_find_present', 'find: the entry of that name',
     [L_(n, 'fnd "%s" sh0' % n, fmt_entry(next(e for e in M0.entries if e.name == n))) for n in ['Nat', 'Eq.rec', 'add', 'cong', 'trans', 'rev']])
case('shelf_find_absent', 'find: None for a name that is not on the shelf (names are matched exactly)',
     [L_('add_comm', 'fnd "add_comm" sh0', 'none'), L_('empty name', 'fnd "" sh0', 'none'), L_('capital', 'fnd "Cong" sh0', 'none'),
      L_('prefix', 'fnd "Nat.re" sh0', 'none'), L_('suffix', 'fnd "ong" sh0', 'none'), L_('with space', 'fnd "cong " sh0', 'none')])

# ----------------------------------------------------------------- usable
case('shelf_usable_entries_fields', 'usable gives the entries themselves, with their fields',
     [L_('list', 'strings.join "\\n" (lists.map (fn (e: shelf.Entry): fent (Some e)) (shelf.usable sh0))' if False else 'ustr (lists.map (fn (e: shelf.Entry): fent (Some e)) (shelf.usable sh0))',
         '[' + ' '.join(fmt_entry(e) for e in M0.entries if e.usable) + ']')])

# --------------------------------------------------------------- mentions
def mn(term_expr, out): return term_expr, out
case('shelf_mentions_basic', 'mentions: the usable entries occurring as a Const, each once, in shelf order',
     [L_('none', 'ustr (shelf.mentions (c "Nat") sh0)', '[]'),
      L_('cong', 'ustr (shelf.mentions (c "cong") sh0)', '[cong]'),
      L_('sym trans', 'ustr (shelf.mentions (App (c "trans") (c "sym")) sh0)', '[sym trans]'),
      L_('twice', 'ustr (shelf.mentions (App (c "cong") (c "cong")) sh0)', '[cong]'),
      L_('shelf order not term order', 'ustr (shelf.mentions (App (App (c "trans") (c "sym")) (c "cong")) sh0)', '[cong sym trans]'),
      L_('not usable', 'ustr (shelf.mentions (App (App (c "add") (c "mul")) (c "Nat.rec")) sh0)', '[]'),
      L_('a variable is not a constant', 'ustr (shelf.mentions (App (Var 0) (Var 1)) sh0)', '[]')])
case('shelf_mentions_nested', 'mentions looks everywhere: under binders, in binder types, in Let parts',
     [L_('lam body', 'ustr (shelf.mentions (Lam (c "Nat") (c "sym")) sh0)', '[sym]'),
      L_('lam type', 'ustr (shelf.mentions (Lam (c "trans") (Var 0)) sh0)', '[trans]'),
      L_('pi', 'ustr (shelf.mentions (Pi (c "sym") (c "cong")) sh0)', '[cong sym]'),
      L_('let type', 'ustr (shelf.mentions (Let (c "sym") (c "Nat") (Var 0)) sh0)', '[sym]'),
      L_('let value', 'ustr (shelf.mentions (Let (c "Nat") (c "trans") (Var 0)) sh0)', '[trans]'),
      L_('let body', 'ustr (shelf.mentions (Let (c "Nat") (c "Nat") (c "cong")) sh0)', '[cong]'),
      L_('deep', 'ustr (shelf.mentions (Lam (c "Nat") (Lam (c "Nat") (App (App (Var 0) (c "cong")) (App (c "trans") (c "cong"))))) sh0)', '[cong trans]')])
case('shelf_mentions_ignores_levels_and_literals', 'mentions: a Const with level arguments still counts; literals, sorts and variables do not',
     [L_('with levels', 'ustr (shelf.mentions (Const "sym" (Cons (LSucc LZero) Nil)) sh0)', '[sym]'),
      L_('literals', 'ustr (shelf.mentions (App (NatLit 3) (StrLit "cong")) sh0)', '[]'),
      L_('sort', 'ustr (shelf.mentions (Sort (LSucc LZero)) sh0)', '[]'),
      L_('a proof from the tests', 'ustr (shelf.mentions (ptm "%s") sh0)' % PD['zero_add'][2], '[cong]'),
      L_('add_succ proof', 'ustr (shelf.mentions (ptm "%s") sh0)' % PD['add_succ'][2], '[]')])

# ------------------------------------------------------------------ admit
def A_(name): return PD[name][1], PD[name][2]

def adm_expr(name, cost, base='sh0'):
    return 'adm "%s" "%s" "%s" %d %s' % (name, PD[name][1], PD[name][2], cost, base)

def mchain(names_costs):
    s = mseed()
    for (nm_, cost) in names_costs:
        ns_ = s.admit(nm_, parse(PD[nm_][1]), parse(PD[nm_][2]), cost)
        assert ns_ is not None
        s = ns_
    return s

def mfmt(s, n):
    e = s.find(n)
    return fmt_entry(e)

s1 = mchain([('add_zero', 2)])
case('shelf_admit_add_zero_entry', 'admit: the new entry is last, origin Found, usable, with the cost given, the size of the proof, no uses',
     [L_('entry', 'fnd "add_zero" (%s)' % adm_expr('add_zero', 2), mfmt(s1, 'add_zero')),
      L_('count', 'count (%s)' % adm_expr('add_zero', 2), str(len(NAMES) + 1)),
      L_('last', 'lastname (%s)' % adm_expr('add_zero', 2), 'add_zero'),
      L_('usable', 'ustr (lists.map nm (shelf.usable (%s)))' % adm_expr('add_zero', 2), '[cong sym trans add_zero]')],
     extra='lastname (s: shelf.Shelf) : str :=\n  match lists.last s.entries:\n    None => "-"\n    Some e => e.name\n')

s2 = mchain([('zero_add', 5)])
case('shelf_admit_zero_add_uses_cong', 'admit: uses is the usable entries the proof mentions (cong; the proof also mentions add and Nat.rec, which are not usable); used_by of cong goes up',
     [L_('zero_add', 'fnd "zero_add" (%s)' % adm_expr('zero_add', 5), mfmt(s2, 'zero_add')),
      L_('cong', 'fnd "cong" (%s)' % adm_expr('zero_add', 5), mfmt(s2, 'cong')),
      L_('sym', 'fnd "sym" (%s)' % adm_expr('zero_add', 5), mfmt(s2, 'sym')),
      L_('trans', 'fnd "trans" (%s)' % adm_expr('zero_add', 5), mfmt(s2, 'trans'))])

chain = [('add_zero', 2), ('add_succ', 3), ('zero_add', 5), ('succ_add', 6)]
s3 = mchain(chain)
def adm_chain(chain_):
    e = 'sh0'
    for (n_, c_) in chain_: e = '(adm "%s" "%s" "%s" %d %s)' % (n_, PD[n_][1], PD[n_][2], c_, e)
    return e
case('shelf_admit_chain_used_by', 'admit four proofs in turn: used_by counts admitted proofs that use the entry',
     [L_(n, 'fnd "%s" %s' % (n, adm_chain(chain)), mfmt(s3, n)) for n in ['cong', 'sym', 'trans', 'add_zero', 'add_succ', 'zero_add', 'succ_add']] +
     [L_('order', 'nmsof %s' % adm_chain(chain), ' '.join(NAMES + [c[0] for c in chain]))])

chain2 = chain + [('add_comm', 6)]
s4 = mchain(chain2)
case('shelf_admit_add_comm_uses_shelf_entries', 'admit add_comm after succ_add and zero_add: its proof mentions cong, sym, trans, zero_add, succ_add, listed in shelf order; each one is used once more',
     [L_(n, 'fnd "%s" %s' % (n, adm_chain(chain2)), mfmt(s4, n)) for n in ['add_comm', 'cong', 'sym', 'trans', 'zero_add', 'succ_add', 'add_zero', 'add_succ']])

s5 = mchain([('add_zero', 2)])
case('shelf_admit_duplicate_name_err', 'admit: a name already taken is an Err, also with a different statement and proof; a seed name too',
     [L_('same name again', 'isok (shelf.admit "add_zero" (pe sa "%s") (pe sa "%s") 2 sa)' % (PD['add_zero'][1], PD['add_zero'][2]), 'err'),
      L_('same name other theorem', 'isok (shelf.admit "add_zero" (pe sa "%s") (pe sa "%s") 3 sa)' % (PD['add_succ'][1], PD['add_succ'][2]), 'err'),
      L_('seed name', 'isok (shelf.admit "add" (pe sa "%s") (pe sa "%s") 3 sa)' % (PD['add_succ'][1], PD['add_succ'][2]), 'err'),
      L_('theorem name of the seed', 'isok (shelf.admit "cong" (pe sa "%s") (pe sa "%s") 3 sa)' % (PD['add_succ'][1], PD['add_succ'][2]), 'err'),
      L_('fresh name', 'isok (shelf.admit "add_succ" (pe sa "%s") (pe sa "%s") 3 sa)' % (PD['add_succ'][1], PD['add_succ'][2]), 'ok')],
     extra='sa : shelf.Shelf := %s\n' % adm_expr('add_zero', 2))

case('shelf_admit_duplicate_content_err', 'admit: an entry that already has the same statement and the same proof makes it an Err, whatever the new name',
     [L_('again as another name', 'isok (shelf.admit "add_zero_copy" (pe sa "%s") (pe sa "%s") 2 sa)' % (PD['add_zero'][1], PD['add_zero'][2]), 'err'),
      L_('again with another cost', 'isok (shelf.admit "add_zero_copy2" (pe sa "%s") (pe sa "%s") 9 sa)' % (PD['add_zero'][1], PD['add_zero'][2]), 'err'),
      L_('the same proof written again', 'isok (shelf.admit "add_zero_b" (pe sa "%s") (pe sa "(fn (n Nat) ((@ Eq.refl 1) Nat n))") 2 sa)' % PD['add_zero'][1], 'err'),
      L_('on the seed shelf it is new', 'isok (shelf.admit "add_zero_copy" (pe sh0 "%s") (pe sh0 "%s") 2 sh0)' % (PD['add_zero'][1], PD['add_zero'][2]), 'ok')],
     extra='sa : shelf.Shelf := %s\n' % adm_expr('add_zero', 2))

ALT = '(fn (n Nat) (zero_add n))'
sz_ = size(parse(ALT))
sh_alt = mchain([('zero_add', 5)])
alt_ok = sh_alt.admit('zero_add_b', parse(PD['zero_add'][1]), parse(ALT), 2)
case('shelf_admit_same_statement_other_proof_ok', 'admit: the same statement with a different proof is accepted under a new name; it uses zero_add',
     [L_('ok', 'isok (shelf.admit "zero_add_b" (pe sa "%s") (pe sa "%s") 2 sa)' % (PD['zero_add'][1], ALT), 'ok'),
      L_('entry', 'fnd "zero_add_b" sb', fmt_entry(alt_ok.find('zero_add_b'))),
      L_('zero_add used', 'fnd "zero_add" sb', fmt_entry(alt_ok.find('zero_add'))),
      L_('now a third copy of it', 'isok (shelf.admit "zero_add_c" (pe sb "%s") (pe sb "%s") 2 sb)' % (PD['zero_add'][1], ALT), 'err')],
     extra='sa : shelf.Shelf := %s\nsb : shelf.Shelf := adm "zero_add_b" "%s" "%s" 2 sa\n' % (adm_expr('zero_add', 5), PD['zero_add'][1], ALT))

case('shelf_admit_wrong_proof_err', 'admit: a proof that does not have the statement is refused by the kernel (kernel.add_def)',
     [L_('refl of zero', 'isok (shelf.admit "bad1" (pe sh0 "%s") (pe sh0 "(fn (n Nat) ((@ Eq.refl 1) Nat Nat.zero))") 2 sh0)' % PD['add_zero'][1], 'err'),
      L_('proof of other theorem', 'isok (shelf.admit "bad2" (pe sh0 "%s") (pe sh0 "%s") 2 sh0)' % (PD['add_zero'][1], PD['add_succ'][2]), 'err'),
      L_('a number is not a proof', 'isok (shelf.admit "bad3" (pe sh0 "%s") (pe sh0 "Nat.zero") 2 sh0)' % PD['add_zero'][1], 'err'),
      L_('false statement with refl', 'isok (shelf.admit "bad4" (pe sh0 "((@ Eq 1) Nat Nat.zero (Nat.succ Nat.zero))") (pe sh0 "((@ Eq.refl 1) Nat Nat.zero)") 1 sh0)', 'err'),
      L_('good one', 'isok (shelf.admit "good" (pe sh0 "((@ Eq 1) Nat Nat.zero Nat.zero)") (pe sh0 "((@ Eq.refl 1) Nat Nat.zero)") 1 sh0)', 'ok')])

case('shelf_admit_non_proposition_err', 'admit: the statement must be a proposition (its type is Sort LZero); a type, a term or a function type is not',
     [L_('Nat', 'isok (shelf.admit "t1" (c "Nat") (c "Nat.zero") 1 sh0)', 'err'),
      L_('Pi into Nat', 'isok (shelf.admit "t2" (Pi (c "Nat") (c "Nat")) (Lam (c "Nat") (Var 0)) 1 sh0)', 'err'),
      L_('Type', 'isok (shelf.admit "t3" (Sort (LSucc LZero)) (c "Nat") 1 sh0)', 'err'),
      L_('Prop is a type not a proposition', 'isok (shelf.admit "t4" (Sort LZero) (Pi (c "Nat") (c "Nat")) 1 sh0)' if False else 'isok (shelf.admit "t4" (Sort (LSucc LZero)) (Sort LZero) 1 sh0)', 'err'),
      L_('proposition', 'isok (shelf.admit "t5" (pe sh0 "((@ Eq 1) Nat Nat.zero Nat.zero)") (pe sh0 "((@ Eq.refl 1) Nat Nat.zero)") 1 sh0)', 'ok'),
      L_('implication between propositions', 'isok (shelf.admit "t6" (pe sh0 "(-> ((@ Eq 1) Nat Nat.zero Nat.zero) ((@ Eq 1) Nat Nat.zero Nat.zero))") (pe sh0 "(fn (h ((@ Eq 1) Nat Nat.zero Nat.zero)) h)") 1 sh0)', 'ok')])

case('shelf_admit_bad_names_and_terms_err', 'admit: malformed names and ill-typed statements are refused',
     [L_('empty name', 'isok (shelf.admit "" (pe sh0 "%s") (pe sh0 "%s") 2 sh0)' % (PD['add_zero'][1], PD['add_zero'][2]), 'err'),
      L_('name with space', 'isok (shelf.admit "a b" (pe sh0 "%s") (pe sh0 "%s") 2 sh0)' % (PD['add_zero'][1], PD['add_zero'][2]), 'err'),
      L_('reserved word', 'isok (shelf.admit "fn" (pe sh0 "%s") (pe sh0 "%s") 2 sh0)' % (PD['add_zero'][1], PD['add_zero'][2]), 'err'),
      L_('open statement', 'isok (shelf.admit "o1" (Var 0) (Var 0) 2 sh0)', 'err'),
      L_('unknown constant', 'isok (shelf.admit "o2" (c "nope") (c "nope") 2 sh0)', 'err'),
      L_('ill-typed statement', 'isok (shelf.admit "o3" (App (c "Nat") (c "Nat")) (c "Nat") 2 sh0)', 'err'),
      L_('good name', 'isok (shelf.admit "add_zero" (pe sh0 "%s") (pe sh0 "%s") 2 sh0)' % (PD['add_zero'][1], PD['add_zero'][2]), 'ok')])

case('shelf_admit_old_shelf_unchanged', 'admit gives a new shelf; the old one keeps its entries and its used_by numbers',
     [L_('old count', 'count sh0', str(len(NAMES))),
      L_('new count', 'count sn', str(len(NAMES) + 1)),
      L_('old cong', 'fnd "cong" sh0', mfmt(mseed(), 'cong')),
      L_('new cong', 'fnd "cong" sn', mfmt(s2, 'cong')),
      L_('old has no zero_add', 'fnd "zero_add" sh0', 'none'),
      L_('old env has no zero_add', 'bs (options.is_none (kernel.kind "zero_add" sh0.env))', 'true'),
      L_('new env has it', 'bs (options.is_some (kernel.kind "zero_add" sn.env))', 'true')],
     extra='sn : shelf.Shelf := %s\n' % adm_expr('zero_add', 5))

case('shelf_admit_cost_is_stored', 'admit: the cost argument is stored as given, also when it is not the real cost',
     [L_('cost 0', 'fnd "x0" (%s)' % adm_expr('add_zero', 0).replace('"add_zero"', '"x0"', 1), 'x0 origin=Found usable=true cost=0 size=7 uses=[] used_by=0'),
      L_('cost 77', 'fnd "x1" (%s)' % adm_expr('add_zero', 77).replace('"add_zero"', '"x1"', 1), 'x1 origin=Found usable=true cost=77 size=7 uses=[] used_by=0'),
      L_('cost 123456789', 'fnd "x2" (%s)' % adm_expr('add_zero', 123456789).replace('"add_zero"', '"x2"', 1), 'x2 origin=Found usable=true cost=123456789 size=7 uses=[] used_by=0')])

case('shelf_admit_kind_is_def', 'admit uses kernel.add_def: the constant is a definition whose value is the proof, with the statement as its type',
     [L_('kind', 'kn "zero_add" sn.env', 'def'),
      L_('type', 'bs (tyok "zero_add" sn "%s")' % PD['zero_add'][1], 'true'),
      L_('value', 'bs (valok "zero_add" sn "%s")' % PD['zero_add'][2], 'true'),
      L_('last name of env', 'strings.join "," (lists.drop 20 (kernel.names sn.env))', 'zero_add')],
     extra='''sn : shelf.Shelf := %s
tyok (n: str, s: shelf.Shelf, text: str) : bool :=
  match kernel.type_of n s.env:
    Some t => kernel.same t (pe s text)
    None => false
valok (n: str, s: shelf.Shelf, text: str) : bool :=
  match kernel.value_of n s.env:
    Some t => kernel.same t (pe s text)
    None => false
kn (n: str, e: Env) : str :=
  match kernel.kind n e:
    Some Def => "def"
    Some Theorem => "theorem"
    Some Axiom => "axiom"
    Some _ => "other"
    None => "none"
''' % adm_expr('zero_add', 5))

case('shelf_admit_normal_and_hash', 'admit: normal is the normal form of the statement (numbers written out); hash is kernel.hash (App statement proof)',
     [L_(n, 'bs (nchk "%s" sn)' % n, 'true') for n in ['add_zero', 'add_succ', 'zero_add', 'succ_add']] +
     [L_('hash differs between entries', 'bs (hdiff sn)', 'true')],
     extra='''sn : shelf.Shelf := %s
nchk (n: str, s: shelf.Shelf) : bool :=
  match shelf.find n s:
    None => false
    Some e =>
      match e.proof:
        None => false
        Some p => kernel.same e.normal (nfm Nil e.statement s.env) and e.hash == kernel.hash (App e.statement p)
hdiff (s: shelf.Shelf) : bool :=
  match shelf.find "zero_add" s:
    None => false
    Some a =>
      match shelf.find "succ_add" s:
        None => false
        Some b => not (a.hash == b.hash)
''' % adm_chain(chain))

case('shelf_admit_uses_ignores_nonusable', 'admit: uses holds usable entries only; add_succ and add_zero mention add, Nat.succ, Eq.refl, which are not usable',
     [L_('add_succ', 'fnd "add_succ" (%s)' % adm_expr('add_succ', 3), mfmt(mchain([('add_succ', 3)]), 'add_succ')),
      L_('add_zero', 'fnd "add_zero" (%s)' % adm_expr('add_zero', 2), mfmt(mchain([('add_zero', 2)]), 'add_zero')),
      L_('cong untouched', 'fnd "cong" (%s)' % adm_expr('add_succ', 3), mfmt(mchain([('add_succ', 3)]), 'cong'))])

TWICE_ST = '((@ Eq 1) Nat (Nat.succ Nat.zero) (Nat.succ Nat.zero))'
TWICE_PF = '(trans Nat (Nat.succ Nat.zero) (Nat.succ Nat.zero) (Nat.succ Nat.zero) (cong Nat Nat Nat.succ Nat.zero Nat.zero ((@ Eq.refl 1) Nat Nat.zero)) (cong Nat Nat Nat.succ Nat.zero Nat.zero ((@ Eq.refl 1) Nat Nat.zero)))'
mt = mseed().admit('twice', parse(TWICE_ST), parse(TWICE_PF), 4)
case('shelf_admit_used_by_once_per_proof', 'admit: a proof that mentions cong twice counts once for cong (uses lists each entry once)',
     [L_('twice', 'fnd "twice" st', fmt_entry(mt.find('twice'))),
      L_('cong', 'fnd "cong" st', fmt_entry(mt.find('cong'))),
      L_('trans', 'fnd "trans" st', fmt_entry(mt.find('trans'))),
      L_('sym', 'fnd "sym" st', fmt_entry(mt.find('sym')))],
     extra='st : shelf.Shelf := adm "twice" "%s" "%s" 4 sh0\n' % (TWICE_ST, TWICE_PF))

case('shelf_admit_size_is_proof_size', 'admit: size is the size of the proof as given (node count, levels not counted)',
     [L_(n, 'ns (sizeof "%s" sn)' % n, str(size(parse(PD[n][2])))) for n in ['add_zero', 'add_succ', 'zero_add', 'succ_add', 'add_comm']] +
     [L_(n + ' size = sz proof', 'bs (sizeok "%s" sn)' % n, 'true') for n in ['zero_add', 'add_comm']],
     extra='''sn : shelf.Shelf := %s
sizeof (n: str, s: shelf.Shelf) : nat :=
  match shelf.find n s:
    None => 9999
    Some e => e.size
sizeok (n: str, s: shelf.Shelf) : bool :=
  match shelf.find n s:
    None => false
    Some e =>
      match e.proof:
        None => false
        Some p => e.size == sz p
''' % adm_chain(chain2))

case('shelf_admit_proof_and_statement_stored', 'admit: the entry keeps the statement and the proof as given',
     [L_('statement', 'bs (stok "zero_add" sn "%s")' % PD['zero_add'][1], 'true'),
      L_('proof', 'bs (pfok "zero_add" sn "%s")' % PD['zero_add'][2], 'true'),
      L_('statement of another', 'bs (stok "zero_add" sn "%s")' % PD['add_zero'][1], 'false')],
     extra='''sn : shelf.Shelf := %s
stok (n: str, s: shelf.Shelf, text: str) : bool :=
  match shelf.find n s:
    None => false
    Some e => kernel.same e.statement (pe s text)
pfok (n: str, s: shelf.Shelf, text: str) : bool :=
  match shelf.find n s:
    None => false
    Some e =>
      match e.proof:
        None => false
        Some p => kernel.same p (pe s text)
''' % adm_expr('zero_add', 5))

case('shelf_admit_new_entry_is_usable_and_mentioned', 'after admit: the entry is in usable (last) and mentions finds it by name',
     [L_('usable', 'ustr (lists.map nm (shelf.usable sn))', '[cong sym trans zero_add succ_add]'),
      L_('mentions zero_add', 'ustr (shelf.mentions (App (c "succ_add") (c "zero_add")) sn)', '[zero_add succ_add]'),
      L_('mentions on old shelf', 'ustr (shelf.mentions (App (c "succ_add") (c "zero_add")) sh0)', '[]'),
      L_('mentions mixed', 'ustr (shelf.mentions (App (App (c "zero_add") (c "cong")) (c "add")) sn)', '[cong zero_add]')],
     extra='sn : shelf.Shelf := %s\n' % adm_chain([('zero_add', 5), ('succ_add', 6)]))

case('shelf_admit_found_entries_have_found_origin', 'admit: seeds stay Seed, admitted entries are Found',
     [L_('origins', 'strings.join " " (lists.map (fn (e: shelf.Entry): ob e.origin) (lists.drop 10 sn.entries))',
         'Seed Seed Seed Seed Seed Seed Seed Seed Seed Seed Found Found'),
      L_('found count', 'ns (lists.length (lists.filter (fn (e: shelf.Entry): isf e.origin) sn.entries))', '2')],
     extra='''sn : shelf.Shelf := %s
isf (o: shelf.Origin) : bool :=
  match o:
    shelf.Found => true
    shelf.Seed => false
''' % adm_chain([('add_zero', 2), ('add_succ', 3)]))

case('shelf_admit_env_accepts_later_proofs', 'admit: the new constant is in the environment, so a later proof can use it by name (add_comm uses zero_add and succ_add)',
     [L_('add_comm ok', 'isok (shelf.admit "add_comm" (pe sn "%s") (pe sn "%s") 6 sn)' % (PD['add_comm'][1], PD['add_comm'][2]), 'ok'),
      L_('add_comm without the lemmas', 'isok (shelf.admit "add_comm" (pe sh0 "%s") (pe sh0 "%s") 6 sh0)' % (PD['add_comm'][1], PD['add_comm'][2]), 'ok' if False else 'err'),
      L_('lemma unknown to the parser', 'prs sh0', 'PARSE-ERR')],
     extra='''sn : shelf.Shelf := %s
prs (s: shelf.Shelf) : str :=
  match kernel.parse "%s" s.env:
    Ok _ => "parsed"
    Err _ => "PARSE-ERR"
''' % (adm_chain([('zero_add', 5), ('succ_add', 6)]), PD['add_comm'][2]))

if __name__ == '__main__':
    print(COUNT)

def adm_chain_names(names):
    costs = {'add_zero': 2, 'add_succ': 3, 'zero_add': 5, 'succ_add': 6, 'add_comm': 6, 'succ_inj': 3}
    e = 'sh0'
    for n_ in names:
        e = '(adm "%s" "%s" "%s" %d %s)' % (n_, PD[n_][1], PD[n_][2], costs.get(n_, 5), e)
    return e
