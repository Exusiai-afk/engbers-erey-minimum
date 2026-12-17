import Extrema.Region
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P : Graph V} {t k : ℕ}

theorem count_once (G : Graph V) (t : ℕ) :
    (∑ P ∈ level G t, ∑ e ∈ G, wt G t P e) ≤ ((level G (t-1)).card : ℚ) := by
  have eq : (∑ P ∈ level G t, ∑ e ∈ G, wt G t P e) = ∑ m ∈ moves G t, share G t m := by
    change (∑ P ∈ level G t, ∑ e ∈ G, share G t (P,e)) = _
    rw [← sum_product]
    symm
    apply sum_subset (filter_subset _ _)
    intro m _ no
    exact if_neg no
  have into : ∀ m ∈ moves G t, result m ∈ level G (t-1) :=
    fun m h => (mem_filter.mp h).2.2
  rw [eq,← sum_fiberwise_of_maps_to into]
  calc
    _ ≤ ∑ _Q ∈ level G (t-1), (1:ℚ) := by
      apply sum_le_sum
      intro Q _
      change ∑ m ∈ pre G t Q, share G t m ≤ _
      by_cases empty : pre G t Q = ∅
      · simp [empty]
      have nz : ((pre G t Q).card : ℚ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr empty)
      have each : ∀ m ∈ pre G t Q, share G t m = 1 / ((pre G t Q).card : ℚ) := by
        intro m hm
        obtain ⟨h,he⟩ := mem_filter.mp hm
        unfold share
        rw [if_pos h,he]
      rw [sum_congr rfl each,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self nz]
    _ = _ := by simp

theorem row_bound (hs : Simple G) (hc : Connected G) (hn : (verts G).card = 2*t)
    (he : G.card + 1 = 2*t+k) (ht : k < t) (pl : P ∈ level G t) :
    ((t-1-k : ℕ) : ℚ) ≤ ∑ e ∈ G, wt G t P e := by
  have good := whole_good hs hc hn (by omega) pl
  have hp := full_of_level hs hn pl
  have eq : internalEdges G P P = G \ P := by
    apply filter_true_of_mem
    intro e h x hx
    exact hp.cover (mem_verts.mpr ⟨e,(mem_sdiff.mp h).1,hx⟩)
  have hcP := (mem_level.mp pl).2
  unfold Good score at good
  rw [eq,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hp.sub,hcP] at good
  have ar : (G.card - t) + (t-1-k) + 2 = 2*t := by omega
  have ar' : ((G.card - t : ℕ) : ℚ) + ((t-1-k : ℕ) : ℚ) + 2 = 2*(t : ℚ) := by
    exact_mod_cast ar
  have sub : ∑ e ∈ G \ P, wt G t P e ≤ ∑ e ∈ G, wt G t P e :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => wt_nonneg)
  linarith

/-- Inequality (1) of the note, using actual counts of maximal matchings. -/
theorem switch_count (hs : Simple G) (hc : Connected G) (hn : (verts G).card = 2*t)
    (he : G.card + 1 = 2*t+k) (ht : k < t) :
    (t-1-k) * (level G t).card ≤ (level G (t-1)).card := by
  have h := le_trans (sum_le_sum (fun _ hp => row_bound hs hc hn he ht hp)) (count_once G t)
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact_mod_cast h

theorem perfect_fraction (hs : Simple G) (hc : Connected G) (hn : (verts G).card = 2*t)
    (he : G.card + 1 = 2*t+k) (ht : k < t) :
    (t-k) * (level G t).card ≤ (family G).card := by
  have d : Disjoint (level G t) (level G (t-1)) := by
    apply disjoint_left.mpr
    intro M h1 h2
    have := (mem_level.mp h1).2
    have := (mem_level.mp h2).2
    omega
  have sub : level G t ∪ level G (t-1) ⊆ family G :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have h := card_le_card sub
  rw [card_union_of_disjoint d] at h
  have sw := switch_count hs hc hn he ht
  rw [show t-k = (t-1-k)+1 by omega,add_mul,one_mul]
  omega

theorem total_even (hs : Simple G) (hn : (verts G).card = 2*t) :
    total G ≤ (t-1)*(family G).card + (level G t).card := by
  calc
    _ ≤ ∑ M ∈ family G, ((t-1) + if M.card = t then 1 else 0) := by
      apply sum_le_sum
      intro M hM
      have := twice_card_le hs (mem_family.mp hM)
      split <;> omega
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      simp [level,Nat.mul_comm]

/-- The order-independent upper bound, with no switch hypothesis. -/
theorem even_upper (hs : Simple G) (hc : Connected G) (hn : (verts G).card = 2*t)
    (he : G.card + 1 = 2*t+k) (ht : k < t) :
    mean G ≤ (t : ℚ) - 1 + 1 / ((t-k : ℕ) : ℚ) := by
  have pf := perfect_fraction hs hc hn he ht
  have te := total_even hs hn
  have positive : (0 : ℚ) < ((t-k : ℕ) : ℚ) := by exact_mod_cast (show 0 < t-k by omega)
  have num : (total G : ℚ) ≤ ((t-1 : ℕ) : ℚ)*(family G).card + (level G t).card := by
    exact_mod_cast te
  have cnt : ((t-k : ℕ) : ℚ)*(level G t).card ≤ (family G).card := by exact_mod_cast pf
  rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at num
  unfold mean
  apply (div_le_iff₀ (by exact_mod_cast family_pos hs : (0:ℚ) < (family G).card)).mpr
  rw [add_mul]
  apply num.trans
  apply add_le_add_left
  rw [div_mul_eq_mul_div,one_mul]
  exact (le_div_iff₀ positive).mpr (by rwa [mul_comm])

theorem odd_mean (hs : Simple G) (hn : (verts G).card = 2*t+1) : mean G ≤ (t:ℚ) := by
  apply (div_le_iff₀ (by exact_mod_cast family_pos hs : (0:ℚ) < (family G).card)).mpr
  exact_mod_cast odd_upper hs hn

end Extrema
