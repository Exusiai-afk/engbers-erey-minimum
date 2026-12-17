import Extrema.Tricyclic
namespace Extrema
open Finset

/-- Second even construction of §4, with the hub on a K₂. -/
def fourteen : List (Finset ℕ) :=
  [{0,1},{2,3},{3,4},{4,5},{5,2},{6,7},{7,8},{8,9},{9,6},
   {10,11},{11,12},{12,13},{13,10},{0,2},{0,6},{0,10}]

set_option maxHeartbeats 10000000

theorem fourteen_base : Base fourteen.toFinset 14 := by
  constructor
  · unfold Simple; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Back; decide +kernel

theorem fourteen_data : Data fourteen.toFinset 14 32 200 8 48 :=
  certifyData fourteen_base (by decide +kernel) (by decide +kernel) (by decide +kernel)

def withArms (H : Graph ℕ) (n : ℕ) : ℕ → Graph ℕ
  | 0 => H
  | r+1 => more (withArms H n r) (n+2*r)

theorem arms_data {H : Graph ℕ} {t : ℕ} (ht : 6 ≤ t)
    (b : Data H (2*t) (8*(t-3)) ((t-1)*(8*(t-3))+8) 8 (8*(t-1))) (r : ℕ) :
    Data (withArms H (2*t) r) (2*(t+r)) (8*(t+r-3))
      ((t+r-1)*(8*(t+r-3))+8) 8 (8*(t+r-1)) := by
  induction r with
  | zero => exact b
  | succ r ih =>
    rw [withArms,← Nat.left_distrib,Nat.add_succ,
      show t+r+1-3 = t+r-3+1 by omega,show t+r+1-1 = t+r-1+1 by omega]
    convert ih.step (by omega) using 1
    ring

theorem arms_mean {H : Graph ℕ} {t : ℕ} (ht : 6 ≤ t)
    (b : Data H (2*t) (8*(t-3)) ((t-1)*(8*(t-3))+8) 8 (8*(t-1))) (r : ℕ) :
    Tri (withArms H (2*t) r) (2*(t+r)) ∧
    mean (withArms H (2*t) r) = ((t+r:ℕ):ℚ)-1 + 1/(((t+r:ℕ):ℚ)-3) := by
  have h := arms_data ht b r
  refine ⟨h.toBase.tri,?_⟩
  unfold mean
  rw [h.size,h.num]
  have pos : 0 < ((t+r:ℕ):ℚ)-3 :=
    sub_pos.mpr (by exact_mod_cast (show 3 < t+r by omega))
  rw [Nat.cast_add] at pos
  push_cast [show 3 ≤ t+r by omega,show 1 ≤ t+r by omega]
  field_simp

theorem square_hub (r : ℕ) :
    Tri (withArms twelve.toFinset 12 r) (2*(6+r)) ∧
    mean (withArms twelve.toFinset 12 r) = ((6+r:ℕ):ℚ)-1 + 1/(((6+r:ℕ):ℚ)-3) :=
  arms_mean (t:=6) (by decide) twelve_data r

theorem edge_hub (r : ℕ) :
    Tri (withArms fourteen.toFinset 14 r) (2*(7+r)) ∧
    mean (withArms fourteen.toFinset 14 r) = ((7+r:ℕ):ℚ)-1 + 1/(((7+r:ℕ):ℚ)-3) :=
  arms_mean (t:=7) (by decide) fourteen_data r

end Extrema
