import Extrema.Completions
namespace Extrema.Small
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V} {f : V → ℕ} {a : List ℕ}
    {l : List (Finset V)} {S : Finset V}

theorem leaf (inj : Set.InjOn f (verts G)) (all : a.toFinset = G.image (bits f))
    (sub : S ⊆ verts G) :
    a.all (fun e => (e &&& bits f S) != 0) = true ↔ ∀ e ∈ G, ∃ x ∈ e, x ∈ S := by
  rw [List.all_eq_true]
  constructor
  · intro h e he
    have m : bits f e ∈ a := List.mem_toFinset.mp (all.symm ▸ mem_image_of_mem _ he)
    exact not_disjoint_iff.mp (by simpa [bits_disjoint inj (subverts he) sub] using h _ m)
  · intro h z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp (all ▸ List.mem_toFinset.mpr hz : z ∈ G.image (bits f))
    simpa [bits_disjoint inj (subverts he) sub] using not_disjoint_iff.mpr (h e he)

theorem scan_eq (inj : Set.InjOn f (verts G)) (all : a.toFinset = G.image (bits f))
    (sub : S ⊆ verts G) (nd : l.Nodup) (inc : l.toFinset ⊆ G) (k : ℕ) :
    scan a (l.map (bits f)) (bits f S) k = stats G l.toFinset S k := by
  induction l generalizing S k with
  | nil =>
    have w : ways (∅ : Graph V) S = {∅} := by
      ext M
      rw [mem_ways,mem_singleton,subset_empty]
      exact ⟨And.left, by rintro rfl; simp [Matching,verts]⟩
    simp [scan,stats,w,contribution,leaf inj all sub,verts]
    rfl
  | cons e l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,insert_subset_iff] at inc
    have eg := subverts inc.1
    rw [List.map_cons,scan,List.toFinset_cons]
    simp only [bits_disjoint inj eg sub,ih sub nd inc.2 k]
    by_cases h : Disjoint e S
    · rw [if_pos h,← bits_union,ih (union_subset eg sub) nd inc.2,
        take_step (by simpa using no) h]
      rfl
    · rw [if_neg h]
      unfold stats
      rw [blocked h]

/-- Every accepting test bounds the rational mean of the original graph. -/
theorem scan_sound (hs : Simple G) (inj : Set.InjOn f (verts G))
    (nd : l.Nodup) (eq : l.toFinset = G) {p q : ℕ} (pos : 0 < q)
    (ok : test p q (l.map (bits f)) = true) : mean G ≤ (p:ℚ)/q := by
  have hh := scan_eq (a := l.map (bits f)) inj (by ext; simp [← eq])
    (empty_subset _) nd eq.le 0
  rw [bits_empty,eq,stats_eq] at hh
  unfold test at ok
  simp only [hh,decide_eq_true_eq] at ok
  unfold mean
  rw [div_le_div_iff₀ (by exact_mod_cast family_pos hs) (by exact_mod_cast pos),mul_comm]
  exact_mod_cast ok

end Extrema.Small
