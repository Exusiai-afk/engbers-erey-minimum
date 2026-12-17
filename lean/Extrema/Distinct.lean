import Extrema.Large
namespace Extrema
open Finset

def degree (H : Graph ℕ) (x : ℕ) := (H.filter fun e => x ∈ e).card

theorem degree_mono {H : Graph ℕ} {f : ℕ → ℕ} (inj : Set.InjOn f (verts H)) (x : ℕ) :
    degree H x ≤ degree (rename f H) (f x) := by
  apply card_le_card_of_injOn (Finset.image f) _ (edge_inj inj (filter_subset _ _))
  intro e he
  obtain ⟨m,hx⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem f hx⟩

theorem absent_degree {H : Graph ℕ} {x : ℕ} (no : x ∉ verts H) : degree H x = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun e h =>
    no (mem_verts.mpr ⟨e,(mem_filter.mp h).1,(mem_filter.mp h).2⟩)

theorem degree_step {H : Graph ℕ} {n : ℕ} (base : Base H n) (pos : 0 < n) (x : ℕ) :
    degree (more H n) x = degree H x + (if x = n ∨ x = n+1 then 1 else 0) +
      (if x = n ∨ x = 0 then 1 else 0) := by
  have fresh := fresh_pair base.fresh.1
  have ne : ({n,0} : Finset ℕ) ≠ {n,n+1} := by
    intro eq
    have := show 0 ∈ ({n,n+1} : Finset ℕ) by rw [← eq];simp
    simp at this
    omega
  unfold degree more arm
  rw [filter_insert,filter_insert]
  have h1 : ({n,n+1} : Finset ℕ) ∉ H.filter (fun e => x ∈ e) := by simp [fresh]
  have h2 : ({n,0} : Finset ℕ) ∉ H.filter (fun e => x ∈ e) := by simp [fresh]
  simp only [mem_insert,mem_singleton]
  split <;> split <;> simp [h1,h2,ne]

theorem arm_degrees {H : Graph ℕ} {n : ℕ} (base : Base H n) (pos : 0 < n)
    (bound : ∀ x, degree H x ≤ 4) (r : ℕ) :
    Base (withArms H n r) (n+2*r) ∧ degree (withArms H n r) 0 = degree H 0 + r ∧
    ∀ x, degree (withArms H n r) x ≤ 4+r := by
  induction r with
  | zero => exact ⟨base,rfl,bound⟩
  | succ r ih =>
    obtain ⟨b,h,d⟩ := ih
    rw [withArms,show n+2*(r+1) = n+2*r+2 by omega]
    refine ⟨b.more (by omega),?_,?_⟩
    · rw [degree_step b (by omega),h]
      split <;> split <;> omega
    · intro x
      rw [degree_step b (by omega)]
      have := d x
      have := absent_degree b.fresh.1
      by_cases eq : x = n+2*r
      · subst x; split <;> split <;> omega
      split <;> split <;> omega

theorem models_distinct {t : ℕ} (ht : 7 ≤ t) :
    ¬ CopyOf (withArms fourteen.toFinset 14 (t-7)) (withArms twelve.toFinset 12 (t-6)) := by
  have bound {H : Graph ℕ} (h : ∀ x ∈ verts H, degree H x ≤ 4) : ∀ x, degree H x ≤ 4 := by
    intro x
    by_cases m : x ∈ verts H
    · exact h x m
    rw [absent_degree m];decide
  have s := arm_degrees twelve_base (by decide) (bound (by decide +kernel)) (t-6)
  have e := arm_degrees fourteen_base (by decide) (bound (by decide +kernel)) (t-7)
  rintro ⟨f,inj,eq⟩
  have h := degree_mono inj 0
  rw [eq,s.2.1,show degree twelve.toFinset 0 = 4 by decide +kernel] at h
  have := e.2.2 (f 0)
  omega

end Extrema
