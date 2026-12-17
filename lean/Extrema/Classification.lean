import Extrema.Distinct
import Extrema.SmallClass
import Extrema.Values

/-! Complete classification, including all exceptional even orders. -/
namespace Extrema
variable {V : Type} [DecidableEq V] {G : Graph V} {t : ℕ}

/-- Models are given by their actual edge sets. The parameter t is half
the order. CopyOf allows arbitrary injective relabelling on the vertices. -/
def EvenShape (G : Graph V) (t : ℕ) : Prop :=
  if t = 2 then CopyOf G four.toFinset else
  if t = 3 then CopyOf G six.toFinset else
  if t = 4 then CopyOf G eight.toFinset else
  if t = 5 then CopyOf G ten.toFinset else
  6 ≤ t ∧ LargeShape G t

theorem tri_even_classification (ht : 2 ≤ t) (h : Tri G (2*t)) :
    mean G = maxVal (2*t) ↔ EvenShape G t := by
  by_cases a : t = 2
  · subst t; exact four_iff h
  by_cases b : t = 3
  · subst t; exact six_iff h
  by_cases c : t = 4
  · subst t; exact eight_iff h
  by_cases d : t = 5
  · subst t; exact ten_iff h
  have big : 6 ≤ t := by omega
  have val : maxVal (2*t) = (t:ℚ)-1 + 1/((t:ℚ)-3) := by
    simp only [maxVal,if_neg (by omega : 2*t ≠ 4),if_neg (by omega : 2*t%2 ≠ 1),
      if_neg (by omega : 2*t ≠ 6),if_neg (by omega : 2*t ≠ 8),
      if_neg (by omega : 2*t ≠ 10),show 2*t/2 = t by omega]
  rw [val,large_iff h big]
  simp [EvenShape,a,b,c,d,big]

/-- Comparison with all tricyclic graphs is equivalent to membership in
the list of isomorphism types, without any numerical premise on the mean. -/
theorem tri_even_best (ht : 2 ≤ t) (h : Tri G (2*t)) :
    (∀ (W : Type) [DecidableEq W] (H : Graph W), Tri H (2*t) → mean H ≤ mean G) ↔
    EvenShape G t := by
  rw [← tri_even_classification ht h]
  have n : 4 ≤ 2*t := by omega
  constructor
  · intro best
    obtain ⟨H,hh,wit⟩ := (tri_extrema (V:=ℕ) n).2.2
    exact le_antisymm ((tri_extrema n).1 _ h).2 (wit ▸ best ℕ H hh)
  · intro eq W _ H hh
    rw [eq]
    exact ((tri_extrema n).1 H hh).2

theorem exclusive_models (ht : 7 ≤ t)
    (a : CopyOf G (withArms twelve.toFinset 12 (t-6)))
    (b : CopyOf G (withArms fourteen.toFinset 14 (t-7))) : False :=
  models_distinct ht (b.symm.trans a)

end Extrema
