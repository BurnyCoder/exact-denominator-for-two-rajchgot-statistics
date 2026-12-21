import PowerSeries511

/-! Small executable checks, separate from the proofs. -/
open Raj

#guard (List.range 7).map (V 0 0) == [0, 1, 2, 4, 8, 16, 32]
#guard (List.range 7).map (V 2 2) == [0, 0, 0, 0, 0, 4, 33]
#guard V 2 2 7 == 119
#guard Ordinary.count 2 2 5 == 4
#guard Ordinary.count 2 2 6 == 33
#guard Ordinary.countWithEmpty 0 0 0 == 1
#guard Ordinary.countWithEmpty 1 0 0 == 0
#guard (List.range 5).map (powLinear 2 1 (V 0 0)) == [0, -1, 0, 0, 0]

#check Raj.conjecture511_ordinary
#check Raj.conjecture511_quotient
