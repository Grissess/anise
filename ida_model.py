import itertools

import z3
from z3 import Or, And, Not, Implies, Bool

TimeVar = z3.Int

def ExactlyOne(*conds):
    return Or(*(
        And(*(
            icond if icond is ocond else Not(icond)
            for icond in conds
        ))
        for ocond in conds
    ))

def to_python(rat):
    if isinstance(rat, z3.IntNumRef):
        return rat.as_long()
    return rat.numerator().as_long() / rat.denominator().as_long()

class Interval(object):
    def __init__(self, name, min=None, max=None):
        self.name = name
        self.start = TimeVar('start_{}_{}'.format(name, id(self)))
        self.end = TimeVar('end_{}_{}'.format(name, id(self)))
        self.t_start = None
        self.t_end = None

    def solution_update(self, mdl):
        self.t_start = to_python(mdl.eval(self.start))
        self.t_end = to_python(mdl.eval(self.end))

    def __repr__(self):
        return '<Interval {}{}>'.format(
            self.name,
            ' {}-{} ({})'.format(self.t_start, self.t_end, self.t_end - self.t_start)
            if self.t_start is not None else '',
        )

def NormalInterval(a):
    return a.end >= a.start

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

def StartsAt(a, t):
    return a.start == t

def EndsAt(a, t):
    return a.end == t

def HasDuration(a, t):
    return a.end == a.start + t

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
