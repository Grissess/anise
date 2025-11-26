import itertools

from minisat_model import *

class Intervalled(object):
    def __init__(self, domain, *args):
        self.domain = domain
        self.full_name = ('_'.join(('{}',) * (len(args) + 1))).format(*args, id(self))
        self.interval = Interval(self.full_name, domain.t_start, domain.t_end)

    def __repr__(self):
        return self.full_name

    @apply_tracking
    def normal_model(self):
        return NormalInterval(self.interval)

    def solution_update(self, mdl):
        self.interval.solution_update(mdl)

class ResourceBindable(Intervalled):
    def __init__(self, domain, *args):
        Intervalled.__init__(self, domain, *args)
        self.requires = {}  # priority (int) -> ResourceBinding

    def bind(self, *res, priority=0, full_duration=True, optional=False):
        rb = ResourceBinding(self.domain, res, self, full_duration, optional)
        if priority not in self.requires:
            self.requires[priority] = set()
        self.requires[priority].add(rb)
        return rb

    @property
    def all_priorities(self):
        ret = set()

        for pri, rbs in self.requires.items():
            ret.add(pri)
            ret.update(rb.all_priorities)

        return ret

    @property
    def all_required_resources(self):
        ret = set()

        for rbs in self.requires.values():
            for rb in rbs:
                ret.update(rb.resources)
            ret.update(rb.all_required_resources)

        return ret

    def resource_model(self, priority, tracker=None):
        clauses = set()

        for pri, rbs in self.requires.items():
            if pri <= priority:
                for rb in rbs:
                    clauses.add(rb.binding_model(priority, tracker=tracker))
                    clauses.add(rb.resource_model(priority, tracker=tracker))

        return And(*clauses)

    def full_normal_model(self, tracker=None):
        clauses = set((self.normal_model(tracker=tracker),))

        for rbs in self.requires.values():
            for rb in rbs:
                clauses.add(rb.normal_model(tracker=tracker))
                clauses.add(rb.full_normal_model(tracker=tracker))

        return And(*clauses)

class Event(ResourceBindable):
    def __init__(self, domain, name, duration=None):
        self.name = name
        self.duration = duration
        ResourceBindable.__init__(self, domain, name)
        domain.add(self)

    @apply_tracking
    def duration_model(self):
        if self.duration is None:
            return True
        return HasDuration(self.interval, self.duration)

class ResourceBinding(ResourceBindable):
    def __init__(self, domain, resources, binding, full_duration=True, optional_below=0):
        self.resources = resources
        if not isinstance(self.resources, tuple):
            self.resources = (self.resources,)
        ResourceBindable.__init__(self, domain, *self.resources, binding)
        self.in_use = tuple(Bool('{}_{}'.format(res.full_name, self.full_name)) for res in self.resources)
        self.selected_resource = None
        self.binding = binding
        self.full_duration = full_duration
        self.optional_below = optional_below
        for resource in self.resources:
            resource.bindings.add(self)

    def __eq__(self, other):
        if not isinstance(other, type(self)):
            return False
        return (self.resources, self.binding) == (other.resources, other.binding)

    def __hash__(self):
        return hash((self.resources, self.binding))

    @apply_tracking
    def binding_model(self, pri):
        if self.full_duration:
            core = Concurrent(self.binding.interval, self.interval)
        else:
            core = EntirelyWithin(self.binding.interval, self.interval)

        quant = ExactlyOne(*self.in_use)
        if pri < self.optional_below:
            quant = Or(quant, And(*(Not(i) for i in self.in_use)))

        return And(quant, core)

    def is_in_use_var(self, res):
        return self.in_use[self.resources.index(res)]

    def solution_update(self, mdl):
        Intervalled.solution_update(self, mdl)

        for idx, bv in enumerate(self.in_use):
            #if mdl.eval(bv):
            if mdl[bv]:
                self.selected_resource = self.resources[idx]
                break

class Resource(Intervalled):
    def __init__(self, domain, name):
        self.name = name
        self.bindings = set()
        Intervalled.__init__(self, domain, name)

    @apply_tracking
    def conflict_model(self):
        clauses = set()

        for a, b in itertools.combinations(self.bindings, 2):
            clauses.add(
                Implies(
                    And(
                        a.is_in_use_var(self),
                        b.is_in_use_var(self),
                    ),
                    Not(Overlaps(a.interval, b.interval, False)),
                )
            )

        return And(*clauses)

    def solution_update(self, mdl):
        Intervalled.solution_update(self, mdl)

        for rb in self.bindings:
            rb.solution_update(mdl)

class Domain(object):
    def __init__(self, t_start, t_end):
        self.t_start = t_start
        self.t_end = t_end
        self.interval = Interval('domain', self.t_start, self.t_end)
        self.events = set()

    def add(self, *evs):
        self.events.update(evs)
        for ev in evs:
            ev.domain = self

    @property
    def all_priorities(self):
        ret = set()

        for ev in self.events:
            ret.update(ev.all_priorities)

        return ret

    @property
    def all_required_resources(self):
        ret = set()

        for ev in self.events:
            ret.update(ev.all_required_resources)

        return ret

    @property
    def all_resource_bindings(self):
        ret = set()

        for res in self.all_required_resources:
            ret.update(res.bindings)

        return ret

    @apply_tracking
    def normal_model(self):
        return NormalInterval(self.interval)

    def full_normal_model(self, tracker=None):
        return And(
            self.normal_model(tracker=tracker),
            *(ev.full_normal_model(tracker=tracker) for ev in self.events),
            *(res.normal_model(tracker=tracker) for res in self.all_required_resources),
        )

    @apply_tracking
    def bounding_model(self):
        return And(
            StartsAt(self.interval, self.t_start),
            EndsAt(self.interval, self.t_end),
        )

    @apply_tracking
    def containing_model(self):
        return And(*(
            EntirelyWithin(self.interval, ev.interval, True)
            for ev in self.events
        ), *(
            EntirelyWithin(self.interval, rb.interval, True)
            for rb in self.all_resource_bindings
        ))

    def full_duration_model(self, tracker=None):
        return And(*(
            ev.duration_model(tracker=tracker)
            for ev in self.events
        ))

    def full_resource_model(self, priority, tracker=None):
        return And(*(
            ev.resource_model(priority, tracker=tracker)
            for ev in self.events
        ))

    def full_conflict_model(self, tracker=None):
        return And(*(
            res.conflict_model(tracker=tracker)
            for res in self.all_required_resources
        ))

    def model(self, priority, tracker=None):
        return And(
            self.bounding_model(tracker=tracker),
            self.containing_model(tracker=tracker),
            self.full_normal_model(tracker=tracker),
            self.full_duration_model(tracker=tracker),
            self.full_resource_model(priority, tracker=tracker),
            self.full_conflict_model(tracker=tracker),
        )

    def solution_update(self, mdl):
        self.interval.solution_update(mdl)

        for ev in self.events:
            ev.solution_update(mdl)

        for res in self.all_required_resources:
            res.solution_update(mdl)
