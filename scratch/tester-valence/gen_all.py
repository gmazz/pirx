import base
import gen_terms, gen_shelf, gen_moves
import gen_engine, gen_engine2, gen_req
gen_moves.VALPROG()
gen_engine2.VALENGINE()
print(base.COUNT, sum(base.COUNT.values()))
