# anise

Back in 2015, `anise` was the codename of a scheduler designed for
conventions--it would take a list of Events (what they sound like, with a start
and end time) to be put into a Domain (the full span of a schedule, i.e. what
time range is under consideration, along with the minimum granularity--every 30
minutes, for example), and it would allow binding one or more events to
Resources (e.g. rooms, equipment, presenters) that they cannot share at the
same time. The output of the model would be a valid schedule, if one existed.

This work has been abandoned since then--not for lack of merit, but because the
sizes of SAT models generated in this way are appreciable, and UNSAT is a much
harder problem than SAT (as it spans a `forall input: no solution` rather than
`exists: a solution`). Thus, very few if any optimization techniques in
contemporary solvers in 2015 would allow one to conclude that "no schedule
exists under those constraints" in a reasonable amount of time.

It's still published to leaf through, though, just in case it helps someone.
Among some worthwhile observations are pure-Python implementations of the
Tseytin transform and the "Commander Variable" method from _Efficient CNF
Encoding for Selecting 1 from N Objects_ ([Klieber, Kwon 2007][kk07]).

This was planned to be the backend to a frontend called `absinthe` for allowing
regular humans to adjust the parameters and ask for solutions. Alas, that was
never even started.

[kk07]: http://www.cs.cmu.edu/~wklieber/papers/2007_efficient-cnf-encoding-for-selecting-1.pdf
