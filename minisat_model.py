import operator, functools

from satispy import Variable, Cnf

Bool = Variable

#XXX hax
def _Variable_repr(self):
    return '{}({!r})'.format(type(self).__name__, self.name)
Variable.__repr__ = _Variable_repr

#XXX mega hax
def transmute(v, nv):
    v.__class__ = nv.__class__
    v.__dict__ = nv.__dict__

ALWAYS_TRUE = Variable('ALWAYS_TRUE')

def tseytin(ex):
    print('t1')
    Ex.aoize(ex)
    print('t2')
    Ex.de_morganize(ex)
    print('t3')
    Ex.dn_elim(ex)
    print('t4')
    bt = BinTree.from_ex(ex)
    print('t5')
    mdl, ov = bt.model()
    print('t6')
    c = Cnf()
    c.dis = [frozenset([ov])] + [frozenset(i) for i in mdl]
    return c, mdl, ov

class Lit(object):
    def __init__(self, var, pos=True):
        self.var = var
        self.pos = pos

    def model(self):
        if self.pos:
            return (), self.var
        else:
            return (), -self.var

    def eval_with(self, mdl):
        if self.pos:
            return mdl[self.var]
        else:
            return not mdl[self.var]

    @classmethod
    def from_ex(cls, n):
        if Ex.is_var(n):
            return Lit(n)
        if n.T == 'Not' and Ex.is_var(n.ex):
            return Lit(n.ex, False)
        raise TypeError(type(n), 'not aoid, de_morganized and/or dn_elimd')

    def __repr__(self):
        return '{}{}'.format('' if self.pos else '-', self.var)

class BinTree(object):
    def __init__(self, l, o, r):
        self.l = l
        self.o = o
        self.r = r
        self.var = Variable('bt_{}'.format(id(self)))

    def eval_with(self, mdl):
        if self.o == 'And':
            return self.l.eval_with(mdl) and self.r.eval_with(mdl)
        else:
            return self.l.eval_with(mdl) or self.r.eval_with(mdl)

    def model(self):
        lex, lov = self.l.model()
        rex, rov = self.r.model()
        ov = self.var
        if self.o == 'And':
            return lex + rex + ((-lov, -rov, ov), (lov, -ov), (rov, -ov)), ov
        else:
            return lex + rex + ((lov, rov, -ov), (-lov, ov), (-rov, ov)), ov

    @classmethod
    def from_ex(cls, n):
        if Ex.is_var(n) or n.T == 'Not':
            return Lit.from_ex(n)
        if n.T not in ('And', 'Or'):
            raise TypeError(type(n))
        c = n.children()
        if not c:
            if n.T == 'And':
                return Lit.from_ex(ALWAYS_TRUE)
            else:
                return Lit.from_ex(Not(ALWAYS_TRUE))
        if len(c) == 1:
            return BinTree.from_ex(c[0])
        mid = len(c) // 2
        if n.T == 'And':
            return BinTree(BinTree.from_ex(And(*(c[:mid]))), n.T, BinTree.from_ex(And(*(c[mid:]))))
        else:
            return BinTree(BinTree.from_ex(Or(*(c[:mid]))), n.T, BinTree.from_ex(Or(*(c[mid:]))))

    def __repr__(self):
        return '{}({!r}, {!r}, {!r})'.format(
            type(self).__name__, self.l, self.o, self.r,
        )

class Ex(object):
    VAR_NUM = 0
    @classmethod
    def gen_var(cls):
        Ex.VAR_NUM += 1
        return Ex.VAR_NUM - 1

    def children(self):
        raise NotImplementedError()

    def __repr__(self):
        return '{}{!r}'.format(type(self).__name__, self.children())

    @staticmethod
    def is_var(n):
        return n.__class__ is Variable

    @staticmethod
    def aoize(n):
        if Ex.is_var(n):
            return
        if n.T == 'Implies':
            l, r = n.children()
            transmute(n, Or(Not(l), r))
        for c in n.children():
            Ex.aoize(c)

    @staticmethod
    def de_morganize(n):
        if Ex.is_var(n):
            return
        if n.T == 'Not' and (not Ex.is_var(n.ex)) and n.ex.T in ('And', 'Or'):
            c = n.ex.children()
            if n.ex.T == 'And':
                inst = Or(*map(Not, c))
            else:
                inst = And(*map(Not, c))
            transmute(n, inst)
        for c in n.children():
            Ex.de_morganize(c)

    @staticmethod
    def dn_elim(n):
        if Ex.is_var(n):
            return
        if n.T == 'Not' and (not Ex.is_var(n.ex)) and n.ex.T == 'Not':
            transmute(n, n.ex.ex)
        if Ex.is_var(n):
            return
        for c in n.children():
            Ex.dn_elim(c)

    @staticmethod
    def eval_with(n, mdl):
        if Ex.is_var(n):
            return mdl[n]
        if n.T == 'Not':
            return not Ex.eval_with(n.ex, mdl)
        if n.T == 'And':
            return functools.reduce(lambda x, y: x and Ex.eval_with(y, mdl), n.exs, True)
        if n.T == 'Or':
            return functools.reduce(lambda x, y: x or Ex.eval_with(y, mdl), n.exs, False)
        if n.T == 'Implies':
            return (not Ex.eval_with(n.lex, mdl)) or Ex.eval_with(n.rex, mdl)
        raise TypeError(type(n))

class ComEx(Ex):
    def __init__(self, *exs):
        self.exs = list(exs)

    def children(self):
        return self.exs

class UnEx(Ex):
    def __init__(self, ex):
        self.ex = ex

    def children(self):
        return [self.ex]

class BinEx(Ex):
    def __init__(self, lex, rex):
        self.lex = lex
        self.rex = rex

    def children(self):
        return [self.lex, self.rex]

class Not(UnEx):
    T = 'Not'

class And(ComEx):
    T = 'And'

class Or(ComEx):
    T = 'Or'

class Implies(BinEx):
    T = 'Implies'

def apply_tracking(f):
    def __inner(self, *args, f=f, tracker=None):
        return f(self, *args)
    return __inner

class CommanderTree(object):
    def __init__(self, vars, off=0):
        if not vars:
            self.cmd = ALWAYS_TRUE
            self.leaf = True
            return
        if len(vars) == 1:
            self.cmd = vars[0]
            self.leaf = True
            return
        mid = len(vars) // 2
        self.l, self.r = CommanderTree(vars[:mid], off), CommanderTree(vars[mid:], off+mid)
        self.cmd = Variable('cmd_{}_{}_{}'.format(off, off+len(vars), id(self)))
        self.leaf = False

    def exactly_one_cnf(self):
        if self.leaf:
            return (), self.cmd
        lc, l = self.l.exactly_one_cnf()
        rc, r = self.r.exactly_one_cnf()
        return lc + rc + (
            (Not(l), Not(r)),
            (Not(self.cmd), l, r),
            (self.cmd, Not(l)), (self.cmd, Not(r)),
        ), self.cmd

    def exactly_one(self):
        clauses, cmd = self.exactly_one_cnf()
        return And(*(
            Or(*i) for i in clauses
        ), cmd)

class FiniteDomain(object):
    def __init__(self, name, min, max):
        self.name = name
        self.min = min
        self.max = max
        self.vars = tuple(Bool('{}_{}_{}'.format(name, val, id(self))) for val in self.values)
        self.cmdt = CommanderTree(self.vars)
        self.t_value = None

    @property
    def range(self):
        return self.max - self.min
    
    @property
    def values(self):
        return range(self.min, self.max + 1)

    def selected(self, mdl):
        for val, var in zip(self.values, self.vars):
            if mdl[var]:
                return val

    def unique_model(self):
        return self.cmdt.exactly_one()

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
            if self.t_start is not None and self.t_end is not None else '',
        )

def NormalInterval(a):
    return And(a.unique_model(), a.start <= a.end)

def StartsAt(a, t):
    return a.start.set(t)

def EndsAt(a, t):
    return a.end.set(t)

def HasDuration(a, t):
    return a.start.eq_offset(a.end, t)

def StartsAfter(before, after, at=False):
    if at:
        return before.start <= after.start
    return before.start < after.start

def EndsAfter(before, after, at=False):
    if at:
        return before.end <= after.end
    return before.end < after.end

def StartsWith(a, b):
    return a.start == b.start

def EndsWith(a, b):
    return a.end == b.end

def EntirelyWithin(outer, inner, at=True):
    return And(StartsAfter(outer, inner, at), EndsAfter(inner, outer, at))

def OverlapsTail(before, after, at=False):
    if at:
        return And(before.end >= after.start, before.start <= after.start)
    return And(before.end > after.start, before.start <= after.start)

def Overlaps(a, b, at=False):
    return Or(
        OverlapsTail(a, b, at),
        OverlapsTail(b, a, at),
    )

def Concurrent(a, b):
    return And(StartsWith(a, b), EndsWith(a, b))

def Disjoint(*ivs):
    clauses = set()

    for a, b in itertools.combinations(ivs, 2):
        clauses.add(Not(Overlaps(a, b, False)))

    return And(*clauses)

def ExactlyOne(*conds):
    return CommanderTree(conds).exactly_one()

#def ExactlyOne(*conds):
#    return Or(*(
#        And(*(
#            icond if icond is ocond else Not(icond)
#            for icond in conds
#        ))
#        for ocond in conds
#    ))
