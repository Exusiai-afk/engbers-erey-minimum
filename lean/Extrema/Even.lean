import Extrema.Tricyclic
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V} {t k : ℕ}

/-- Saturation of the bound on the number of perfect matchings leaves no
room for maximal matchings of size less than t-1. -/
theorem saturated_levels (hs : Simple G) (hc : Connected G) (hn : (verts G).card = 2*t)
    (he : G.card + 1 = 2*t+k) (ht : k < t)
    (eq : (t-k)*(level G t).card = (family G).card) :
    family G = level G t ∪ level G (t-1) ∧
    (level G (t-1)).card = (t-1-k)*(level G t).card := by
  have d : Disjoint (level G t) (level G (t-1)) := by
    apply disjoint_left.mpr
    intro M h1 h2
    have := (mem_level.mp h1).2
    have := (mem_level.mp h2).2
    omega
  have sub : level G t ∪ level G (t-1) ⊆ family G :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have sw := switch_count hs hc hn he ht
  have le := card_le_card sub
  rw [card_union_of_disjoint d] at le
  rw [show t-k = (t-1-k)+1 by omega,add_mul,one_mul] at eq
  refine ⟨(eq_of_subset_of_card_le sub ?_).symm,by omega⟩
  rw [card_union_of_disjoint d]
  omega

/-- Recognition by the proportion of perfect matchings alone. -/
theorem even_recognition (hs : Simple G) (hc : Connected G) (hn : (verts G).card = 2*t)
    (he : G.card + 1 = 2*t+k) (ht : k < t) :
    mean G = (t:ℚ) - 1 + 1 / ((t-k : ℕ) : ℚ) ↔
      (t-k)*(level G t).card = (family G).card := by
  have pos : (0:ℚ) < ((t-k : ℕ) : ℚ) := by exact_mod_cast (show 0 < t-k by omega)
  have pf := perfect_fraction hs hc hn he ht
  have cast : ((t-1 : ℕ) : ℚ) = (t:ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [mean,div_eq_iff (by exact_mod_cast (family_pos hs).ne'),add_mul,
    div_mul_eq_mul_div,one_mul,← cast]
  constructor
  · intro eq
    have te := total_even hs hn
    have a : (total G : ℚ) ≤ ((t-1 : ℕ) : ℚ)*(family G).card + (level G t).card :=
      by exact_mod_cast te
    rw [eq] at a
    have b := (div_le_iff₀ pos).mp (le_of_add_le_add_left a)
    apply le_antisymm pf
    rw [mul_comm]
    exact_mod_cast b
  · intro eq
    have levels := (saturated_levels hs hc hn he ht eq).1
    have val : total G = (t-1)*(family G).card + (level G t).card := by
      calc
        _ = ∑ M ∈ family G, ((t-1) + if M.card = t then 1 else 0) := by
            apply sum_congr rfl
            intro M hm
            rw [levels,mem_union] at hm
            rcases hm with h|h <;> have := (mem_level.mp h).2 <;> split <;> omega
        _ = _ := by
          rw [sum_add_distrib,← sum_filter]
          simp [level,Nat.mul_comm]
    have div : ((family G).card : ℚ) / ((t-k : ℕ) : ℚ) = (level G t).card := by
      apply (div_eq_iff pos.ne').mpr
      rw [mul_comm]
      exact_mod_cast eq.symm
    rw [div,val,Nat.cast_add,Nat.cast_mul]

/-- At equality every perfect matching has exactly the minimum row weight. -/
theorem tight_rows (hs : Simple G) (hc : Connected G) (hn : (verts G).card = 2*t)
    (he : G.card + 1 = 2*t+k) (ht : k < t)
    (eq : (t-k)*(level G t).card = (family G).card) {P : Graph V} (pl : P ∈ level G t) :
    ∑ e ∈ G, wt G t P e = ((t-1-k : ℕ) : ℚ) := by
  have hi := count_once G t
  rw [(saturated_levels hs hc hn he ht eq).2,Nat.cast_mul] at hi
  apply le_antisymm _ (row_bound hs hc hn he ht pl)
  by_contra! h
  have lt : (∑ _R ∈ level G t, ((t-1-k : ℕ) : ℚ)) <
      ∑ R ∈ level G t, ∑ e ∈ G, wt G t R e :=
    sum_lt_sum (fun _ m => row_bound hs hc hn he ht m) ⟨_,pl,h⟩
  rw [sum_const,nsmul_eq_mul,mul_comm] at lt
  exact (not_lt.mpr hi) lt

end Extrema
