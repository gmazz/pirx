import re
def holes(s):
    def rep(m):
        body=m.group(1)
        toks=re.findall(r'(?<![\w])_(?![\w])',body)
        if not toks or ',' in body or ':=' in body or body.strip().startswith('fn'): return m.group(0)
        names=['a_h','b_h','c_h']
        it=iter(names)
        nb=re.sub(r'(?<![\w])_(?![\w])',lambda _:next(it),body)
        return '(fn '+' '.join(names[:len(toks)])+': '+nb+')'
    for _ in range(3):
        s=re.sub(r'\(([^()\n]*)\)',rep,s)
    return s
def variant(src,prelude):
    s=re.sub(r'\b(lists|maps|options|results|strings)\.([a-z_]+)',r'\1_\2',src)
    s=holes(s)
    return prelude+'\n'+s
