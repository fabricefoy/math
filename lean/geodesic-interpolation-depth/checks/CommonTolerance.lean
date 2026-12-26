import InterpolationCommonTolerance

open Excursion.Publication

-- Inspect the family as well as the final type: the replay is fixed before
-- the depth schedule, and the gate cost is attained at the stated tolerance.
#print ReplayFamily
#check witness_threshold
#check common_tolerance_growth
#check common_tolerance
#print axioms witness_threshold
#print axioms common_tolerance_growth
#print axioms common_tolerance
