import Extrema.Cover
import Extrema.SixEight
import Extrema.TenCheck

namespace Extrema
variable {V : Type} [DecidableEq V] {n : ℕ}

theorem tri_six_max :
    (∀ G : Graph V, Tri G 6 → mean G ≤ 8/3) ∧ attained 6 (8/3) := by
  refine ⟨fun G h => ?_, example_six⟩
  have hh := Small.check_sound (t:=3) h (by decide) (by decide) (by norm_num) Small.six_checked
  norm_num at hh
  exact hh

theorem tri_eight_max :
    (∀ G : Graph V, Tri G 8 → mean G ≤ 38/11) ∧ attained 8 (38/11) := by
  refine ⟨fun G h => ?_, example_eight⟩
  have hh := Small.check_sound (t:=4) h (by decide) (by decide) (by norm_num) Small.eight_checked
  norm_num at hh
  exact hh

theorem tri_ten_max :
    (∀ G : Graph V, Tri G 10 → mean G ≤ 35/8) ∧ attained 10 (35/8) := by
  refine ⟨fun G h => ?_, example_ten⟩
  have hh := Small.check_sound (t:=5) h (by decide) (by decide) (by norm_num) Small.ten_checked
  norm_num at hh
  exact hh

def minVal (n : ℕ) : ℚ := if n = 4 then 2 else 2 - 1/(3*(n:ℚ)-8)

def maxVal (n : ℕ) : ℚ :=
  let t : ℚ := ↑(n/2 : ℕ)
  if n = 4 then 2 else if n % 2 = 1 then t else
  if n = 6 then 8/3 else if n = 8 then 38/11 else if n = 10 then 35/8 else
    t - 1 + 1/(t-3)

/-- The entire numerical table in Theorem 1, for arbitrary vertex labels.
Both endpoints are attained by graphs on natural-number labels. -/
theorem tri_extrema (hn : 4 ≤ n) :
    (∀ G : Graph V, Tri G n → minVal n ≤ mean G ∧ mean G ≤ maxVal n) ∧
    attained n (minVal n) ∧ attained n (maxVal n) := by
  by_cases four : n = 4
  · subst n
    exact ⟨fun _ h => ⟨(tri_four h).ge,(tri_four h).le⟩,example_four,example_four⟩
  have five : 5 ≤ n := by omega
  have upper : (∀ G : Graph V, Tri G n → mean G ≤ maxVal n) ∧ attained n (maxVal n) := by
    by_cases odd : n % 2 = 1
    · have h := tri_odd_max (V:=V) (t:=n/2) (by omega)
      rw [show 2*(n/2)+1 = n by omega] at h
      simpa only [maxVal,if_neg four,if_pos odd] using h
    by_cases six : n = 6
    · subst n; exact tri_six_max
    by_cases eight : n = 8
    · subst n; exact tri_eight_max
    by_cases ten : n = 10
    · subst n; exact tri_ten_max
    have h := tri_even_max (V:=V) (t:=n/2) (by omega)
    rw [show 2*(n/2) = n by omega] at h
    simpa only [maxVal,if_neg four,if_neg odd,if_neg six,if_neg eight,if_neg ten] using h
  rw [minVal,if_neg four]
  exact ⟨fun G h => ⟨(tri_min five h).1,upper.1 G h⟩,tri_min_attained five,upper.2⟩

end Extrema
