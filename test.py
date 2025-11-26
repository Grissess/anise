import time

from anise import *
#import z3
import satispy

dm = Domain(0, 2)
evs = tuple(Event(dm, i, 1) for i in 'abcd')
rms = tuple(Resource(dm, 'room' + str(i)) for i in (1, 2))
for ev in evs:
    ev.bind(*rms)

def print_evs(e=None):
    if e is None:
        e = evs

    for ev in e:
        print(ev, ev.interval)
        for pri, rbs in ev.requires.items():
            print('\t', pri)
            for rb in rbs:
                print('\t'*2, rb.selected_resource)

#tk = AssertionTracker()
tk = None
print(time.ctime(), 'Generating model')
clauses = dm.model(0, tracker=tk)
#print('Counting vars...')
#n_vars = get_vars(clauses)
#print('Done:', len(n_vars), 'variables')
#print('...done, here they are:')
#print(clauses)
clauses, model, output = tseytin(clauses)
print('\n* '.join('+'.join(('!' if v.inverted else '') + v.name for v in c) for c in clauses.dis))
#print('Tracker:', tk)

#print(time.ctime(), 'Simplifying...')
#simp = z3.simplify(clauses)
print(time.ctime(), 'Checking model')
#slv = z3.Solver()
slv = satispy.solver.Minisat()
#assm = tk.apply_to(slv)
#res = slv.check(*assm)
#slv.add(clauses)
#res = slv.check()
#if res != z3.sat:
#    print('Not satisfiable :(')
#    print('Result:', res)
#    core = slv.unsat_core()
#    print('Core:', core)
#    print('Assumptions:')
#    for v in core:
#        print(v, ':')
#        print(tk.map[str(v)])
#        print()
#else:
#    mdl = slv.model()
#    dm.solution_update(mdl)
#    print(time.ctime(), 'Done!')
res = slv.solve(clauses)
if res.success:
    dm.solution_update(res)
    print(time.ctime(), 'Done!')
    print_evs()
else:
    print(time.ctime(), 'Not satisfiable :(')
