import Extrema.Upper
import Extrema.Minimum
import Extrema.Bases

/-! Quantified results and sharpness for the tricyclic problem.
Graph labels are arbitrary for inequalities, natural numbers for witnesses. -/
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {n t : ℕ} {G : Graph V}

structure Tri (G : Graph V) (n : ℕ) : Prop where
  simple : Simple G
  connected : Connected G
  order : (verts G).card = n
  edges : G.card = n+2

def attained (n : ℕ) (a : ℚ) : Prop := ∃ H : Graph ℕ, Tri H n ∧ mean H = a

theorem Base.tri {H : Graph ℕ} (h : Base H n) : Tri H n :=
  ⟨h.simple,h.back.connected,by rw [h.vs,card_range],h.edges⟩

theorem low_eq (hn : 5 ≤ n) : lower n 3 = 2 - 1 / (3*(n:ℚ)-8) := by
  unfold lower
  push_cast [show 3 ≤ n by omega]
  ring

/-- Sharp lower bound, including the double-star equality description. -/
theorem tri_min (hn : 5 ≤ n) (h : Tri G n) :
    2 - 1 / (3*(n:ℚ)-8) ≤ mean G ∧ (mean G = 2 - 1 / (3*(n:ℚ)-8) ↔ Book G) := by
  rw [← low_eq hn]
  exact minimum h.simple h.order (by rw [h.edges]) (by decide)

theorem tri_min_attained (hn : 5 ≤ n) : attained n (2 - 1 / (3*(n:ℚ)-8)) := by
  obtain ⟨H,hs,hc,hv,he,hm⟩ := lower_attained (k := 3) (by decide) hn
  exact ⟨H,⟨hs,hc,hv,by omega⟩,hm.trans (low_eq hn)⟩

theorem odd_data (ht : 2 ≤ t) :
    ∃ H : Graph ℕ, Data H (2*t+1) (2*t+4) (t*(2*t+4)) 2 (2*t) := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨_,five_data⟩
  | succ t ht ih =>
    obtain ⟨H,h⟩ := ih
    refine ⟨more H (2*t+1),?_⟩
    convert h.step (by omega) using 1
    ring

/-- For every odd admissible order, both a universal upper bound and a witness. -/
theorem tri_odd_max (ht : 2 ≤ t) :
    (∀ H : Graph V, Tri H (2*t+1) → mean H ≤ (t:ℚ)) ∧ attained (2*t+1) (t:ℚ) := by
  refine ⟨fun _ h => odd_mean h.simple h.order,?_⟩
  obtain ⟨H,h⟩ := odd_data ht
  refine ⟨_,h.toBase.tri,?_⟩
  unfold mean
  rw [h.size,h.num,Nat.cast_mul]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem even_data (ht : 6 ≤ t) :
    ∃ H : Graph ℕ, Data H (2*t) (8*(t-3)) ((t-1)*(8*(t-3))+8) 8 (8*(t-1)) := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨_,twelve_data⟩
  | succ t ht ih =>
    obtain ⟨H,h⟩ := ih
    refine ⟨more H (2*t),?_⟩
    have e3 : t + 1 - 3 = t-3+1 := by omega
    have e1 : t + 1 - 1 = t-1+1 := by omega
    rw [e3,e1]
    convert h.step (by omega) using 1
    ring

/-- Sharp even maximum at every order n=2t ≥ 12. -/
theorem tri_even_max (ht : 6 ≤ t) :
    (∀ H : Graph V, Tri H (2*t) → mean H ≤ (t:ℚ) - 1 + 1/((t:ℚ)-3)) ∧
    attained (2*t) ((t:ℚ) - 1 + 1/((t:ℚ)-3)) := by
  have ht3 : 3 ≤ t := by omega
  constructor
  · intro H h
    have up := even_upper (k:=3) h.simple h.connected h.order (by rw [h.edges]) (by omega)
    rw [Nat.cast_sub ht3] at up
    exact_mod_cast up
  obtain ⟨H,h⟩ := even_data ht
  refine ⟨_,h.toBase.tri,?_⟩
  unfold mean
  rw [h.size,h.num]
  push_cast [ht3,show 1 ≤ t by omega]
  have pos : 0 < (t:ℚ)-3 := by exact sub_pos.mpr (by exact_mod_cast (show 3 < t by omega))
  field_simp

/-- Four vertices force the mean to be two. -/
theorem tri_four (h : Tri G 4) : mean G = 2 := by
  have hn := h.order
  have he := h.edges
  have hs := h.simple
  apply le_antisymm
  · have hh : total G ≤ 2*(family G).card := by
      calc
        _ ≤ ∑ _M ∈ family G, 2 := by
          apply sum_le_sum
          intro M hm
          have := twice_card_le hs (mem_family.mp hm)
          omega
        _ = _ := by simp [Nat.mul_comm]
    apply (div_le_iff₀ (by exact_mod_cast family_pos hs : (0:ℚ) < (family G).card)).mpr
    exact_mod_cast hh
  · apply no_singleton hs (card_pos.mp (by omega))
    rintro ⟨e,m⟩
    obtain ⟨u,v,A,B,cl,rfl⟩ := decompose hs m
    rw [cl.vertices] at hn
    rw [cl.edges] at he
    have := card_le_card (show A ⊆ A ∪ B from subset_union_left)
    have := card_le_card (show B ⊆ A ∪ B from subset_union_right)
    omega

/-- The four explicit witness counts below do not use the JS search. -/
theorem example_four : attained 4 2 := by
  refine ⟨_,four_base.tri,?_⟩
  unfold mean
  rw [four_counts.1,four_counts.2]
  norm_num

theorem example_six : attained 6 (8/3) := by
  refine ⟨_,six_base.tri,?_⟩
  unfold mean
  rw [six_counts.1,six_counts.2]
  norm_num

theorem example_eight : attained 8 (38/11) := by
  refine ⟨_,eight_base.tri,?_⟩
  unfold mean
  rw [eight_counts.1,eight_counts.2]
  norm_num

theorem example_ten : attained 10 (35/8) := by
  refine ⟨_,ten_base.tri,?_⟩
  unfold mean
  rw [ten_counts.1,ten_counts.2]
  norm_num

end Extrema
