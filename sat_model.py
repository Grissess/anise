import operator, pprint

from ida_model import ExactlyOne, to_python, Or, And, Not, Implies, Bool, \
        StartsAfter, EndsAfter, StartsWith, EndsWith, EntirelyWithin, \
        OverlapsTail, Overlaps, Concurrent, Disjoint
import ida_model

import z3

def get_vars(astex):
    ret = set()

    def visit(n):
        if z3.is_const(n) and n.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            ret.add(str(n))
        else:
            for c in n.children():
                visit(c)

    visit(astex)
    return ret

class AssertionTracker(object):
    def __init__(self):
        self.map = {}  # name -> expression

    def add(self, name, expr):
        #assert name not in self.map, name
        self.map[name] = expr

    def apply_to(self, slv):
        assm = set()

        for name, expr in self.map.items():
            var = Bool(name)
            slv.assert_and_track(expr, var)
            assm.add(var)

        return assm

    def __repr__(self):
        return pprint.pformat(self.map)

def apply_tracking(f):
    def __inner(self, *args, f=f, tracker=None):
        res = f(self, *args)

        if tracker is not None:
            nm = getattr(self, 'full_name', str(id(self)))
            tracker.add('{}_{}'.format(nm, f.__name__), res)

        return res
    return __inner

class FiniteDomain(object):
    def __init__(self, name, min, max):
        self.name = name
        self.min = min
        self.max = max
        self.vars = tuple(Bool('{}_{}_{}'.format(name, val, id(self))) for val in self.values)
        self.t_value = None

    @property
    def range(self):
        return self.max - self.min
    
    @property
    def values(self):
        return range(self.min, self.max + 1)

    def selected(self, mdl):
        for val, var in zip(self.values, self.vars):
            try:
                if mdl.eval(var):
                    return val
            except z3.Z3Exception:
                continue

    def unique_model(self):
        return ExactlyOne(*self.vars)

    def solution_update(self, mdl):
        self.t_value = self.selected(mdl)

    def map_binpred(self, other, binpred):
        ret = set()

        for val, var in zip(self.values, self.vars):
            fb_set = set()

            for oval, ovar in zip(other.values, other.vars):
                if not binpred(val, oval):
                    fb_set.add(Not(ovar))

            if fb_set:
                ret.add(Implies(var, And(*fb_set)))

        return And(*ret)

    def __lt__(self, other):
        return self.map_binpred(other, operator.lt)

    def __le__(self, other):
        return self.map_binpred(other, operator.le)

    def __gt__(self, other):
        return self.map_binpred(other, operator.gt)

    def __ge__(self, other):
        return self.map_binpred(other, operator.ge)

    def __eq__(self, other):
        return self.eq_offset(other, 0)

    def __ne__(self, other):
        return Not(self.__eq__(other))

    def set(self, value):
        return And(*(
            var if val == value else Not(var)
            for val, var in zip(self.values, self.vars)
        ))

    def eq_offset(self, other, offset):
        eq_set = set()
        imp_set = set()
        ovarmap = {oval - offset: ovar for oval, ovar in zip(other.values, other.vars)}

        for val, var in zip(self.values, self.vars):
            ovar = ovarmap.get(val)
            if ovar is not None:
                eq_set.add(And(var, ovar))
            else:
                imp_set.add(Not(var))

        return And(*imp_set, Or(*eq_set))

    def __repr__(self):
        return '<FiniteDomain {} {}-{}{}>'.format(
            self.name, self.min, self.max,
            ' ({})'.format(self.t_value) if self.t_value is not None else '',
        )

class Interval(object):
    def __init__(self, name, min, max):
        self.name = name
        self.start = FiniteDomain('{}_start'.format(name), min, max)
        self.end = FiniteDomain('{}_end'.format(name), min, max)
        self.t_start = None
        self.t_end = None

    def unique_model(self):
        return And(self.start.unique_model(), self.end.unique_model())

    def solution_update(self, mdl):
        self.start.solution_update(mdl)
        self.end.solution_update(mdl)

        self.t_start = self.start.t_value
        self.t_end = self.end.t_value

    def __repr__(self):
        return '<Interval {}{}>'.format(
            self.name,
            ' {}-{} ({})'.format(self.t_start, self.t_end, self.t_end - self.t_start)
            if self.t_start is not None else '',
        )

def NormalInterval(a):
    return And(a.unique_model(), a.start <= a.end)

def StartsAt(a, t):
    return a.start.set(t)

def EndsAt(a, t):
    return a.end.set(t)

def HasDuration(a, t):
    return a.start.eq_offset(a.end, t)
