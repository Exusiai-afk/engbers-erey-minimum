import Extrema

open Lean Extrema

/- Fail the audit on unexpected axioms, including sorryAx. Allow compiled
Boolean evaluation only in the two finite upper bounds and their corollary. -/
set_option maxHeartbeats 0 in
run_cmd do
  let standard := [`propext, `Classical.choice, `Quot.sound]
  let kernel := [`Extrema.maximal_iff,
    `Extrema.minimum,
    `Extrema.lower_attained,
    `Extrema.switch_count,
    `Extrema.even_upper,
    `Extrema.enumF_ok,
    `Extrema.tri_min,
    `Extrema.tri_min_attained,
    `Extrema.tri_four,
    `Extrema.tri_odd_max,
    `Extrema.tri_even_max,
    `Extrema.example_four,
    `Extrema.example_six,
    `Extrema.example_eight,
    `Extrema.example_ten,
    `Extrema.Small.scan_sound,
    `Extrema.Small.check_sound,
    `Extrema.tri_six_max,
    `Extrema.odd_recognition,
    `Extrema.even_recognition,
    `Extrema.saturated_levels,
    `Extrema.tight_rows,
    `Extrema.square_hub,
    `Extrema.edge_hub]
  let compiled := [`Extrema.tri_eight_max, `Extrema.tri_ten_max, `Extrema.tri_extrema]
  for decl in kernel ++ compiled do
    let allowed := if compiled.contains decl then
        `Lean.ofReduceBool :: `Lean.trustCompiler :: standard
      else standard
    for ax in (← collectAxioms decl) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms Extrema.maximal_iff
#print axioms Extrema.minimum
#print axioms Extrema.lower_attained
#print axioms Extrema.switch_count
#print axioms Extrema.even_upper
#print axioms Extrema.enumF_ok
#print axioms Extrema.tri_min
#print axioms Extrema.tri_min_attained
#print axioms Extrema.tri_four
#print axioms Extrema.tri_odd_max
#print axioms Extrema.tri_even_max
#print axioms Extrema.example_four
#print axioms Extrema.example_six
#print axioms Extrema.example_eight
#print axioms Extrema.example_ten
#print axioms Extrema.Small.scan_sound
#print axioms Extrema.Small.check_sound
#print axioms Extrema.tri_six_max
#print axioms Extrema.odd_recognition
#print axioms Extrema.even_recognition
#print axioms Extrema.saturated_levels
#print axioms Extrema.tight_rows
#print axioms Extrema.square_hub
#print axioms Extrema.edge_hub
#print axioms Extrema.tri_eight_max
#print axioms Extrema.tri_ten_max
#print axioms Extrema.tri_extrema

#check @tri_extrema
#check @tri_odd_max
#check @tri_even_max
#check @tri_min
#check @odd_recognition
#check @even_recognition
