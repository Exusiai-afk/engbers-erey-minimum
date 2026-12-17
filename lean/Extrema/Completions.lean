import Extrema.Masks
namespace Extrema.Small
open Finset
variable {V : Type} [DecidableEq V] {F G M : Graph V} {e S : Finset V}

instance (M : Graph V) : Decidable (Matching M) := by unfold Matching; infer_instance

def ways (F : Graph V) (S : Finset V) :=
  F.powerset.filter fun M => Matching M ∧ Disjoint (verts M) S

@[simp] theorem mem_ways :
    M ∈ ways F S ↔ M ⊆ F ∧ Matching M ∧ Disjoint (verts M) S := by simp [ways]

theorem verts_insert : verts (insert e F) = e ∪ verts F := by simp [verts]

theorem blocked (h : ¬ Disjoint e S) : ways (insert e F) S = ways F S := by
  ext M
  rw [mem_ways,mem_ways]
  refine ⟨fun a => ⟨?_,a.2⟩,fun a => ⟨a.1.trans (subset_insert _ _),a.2⟩⟩
  intro f hf
  rcases mem_insert.mp (a.1 hf) with rfl | m
  · exact (h (Disjoint.mono_left (subverts hf) a.2.2)).elim
  exact m

theorem free (d : Disjoint e S) :
    ways (insert e F) S = ways F S ∪ (ways F (e ∪ S)).image (insert e) := by
  ext M
  rw [mem_ways,mem_union,mem_ways,mem_image]
  constructor
  · rintro ⟨sub,mat,ds⟩
    by_cases h : e ∈ M
    · refine .inr ⟨M.erase e,mem_ways.mpr ⟨?_,?_,?_⟩,insert_erase h⟩
      · intro f hf
        exact (mem_insert.mp (sub (mem_of_mem_erase hf))).resolve_left (mem_erase.mp hf).1
      · exact fun f hf g hg => mat f (mem_of_mem_erase hf) g (mem_of_mem_erase hg)
      · rw [disjoint_union_right]
        refine ⟨disjoint_left.mpr ?_,Disjoint.mono_left (verts_mono (erase_subset _ _)) ds⟩
        intro x hx xe
        obtain ⟨f,hf,xf⟩ := mem_verts.mp hx
        exact (mem_erase.mp hf).1 (mat _ (mem_of_mem_erase hf) _ h _ xf xe)
    · refine .inl ⟨?_,mat,ds⟩
      intro f hf
      exact (mem_insert.mp (sub hf)).resolve_left (by rintro rfl; contradiction)
  · rintro (a|⟨N,hn,rfl⟩)
    · exact ⟨a.1.trans (subset_insert _ _),a.2⟩
    obtain ⟨sub,mat,ds⟩ := mem_ways.mp hn
    obtain ⟨de,dd⟩ := disjoint_union_right.mp ds
    refine ⟨insert_subset_insert _ sub,?_,by rw [verts_insert,disjoint_union_left]; exact ⟨d,dd⟩⟩
    intro f hf g hg x xf xg
    rcases mem_insert.mp hf with rfl|a <;> rcases mem_insert.mp hg with rfl|b
    · rfl
    · exact (disjoint_left.mp de (subverts b xg) xf).elim
    · exact (disjoint_left.mp de (subverts a xf) xg).elim
    · exact mat _ a _ b _ xf xg

def contribution (G : Graph V) (S : Finset V) (k : ℕ) : ℕ × ℕ :=
  if ∀ e ∈ G, ∃ x ∈ e, x ∈ S then (1,k) else 0

def stats (G F : Graph V) (S : Finset V) (k : ℕ) : ℕ × ℕ :=
  ∑ M ∈ ways F S, contribution G (verts M ∪ S) (M.card+k)

theorem take_step (no : e ∉ F) (d : Disjoint e S) (k : ℕ) :
    stats G (insert e F) S k = stats G F S k + stats G F (e ∪ S) (k+1) := by
  have fresh {A : Finset V} {N : Graph V} (h : N ∈ ways F A) : e ∉ N :=
    fun m => no ((mem_ways.mp h).1 m)
  have dis : Disjoint (ways F S) ((ways F (e ∪ S)).image (insert e)) := by
    apply disjoint_left.mpr
    intro M h hm
    obtain ⟨N,_,rfl⟩ := mem_image.mp hm
    exact fresh h (mem_insert_self _ _)
  have inj : Set.InjOn (insert e) (↑(ways F (e ∪ S)) : Set (Graph V)) := by
    intro M m N n eq
    simpa [fresh m,fresh n] using congrArg (fun s : Graph V => s.erase e) eq
  unfold stats
  rw [free d,sum_union dis,sum_image inj]
  congr 1
  apply sum_congr rfl
  intro M hm
  rw [verts_insert,union_comm e,union_assoc,card_insert_of_notMem (fresh hm)]
  congr 1
  omega

theorem stats_eq (G : Graph V) : stats G G ∅ 0 = ((family G).card,total G) := by
  let p := fun M : Graph V => ∀ e ∈ G, ∃ x ∈ e, x ∈ verts M
  have eq : (ways G ∅).filter p = family G := by
    ext M
    simp only [mem_filter,mem_ways,disjoint_empty_right,and_true,mem_family,Maximal,p,mem_verts]
    grind
  unfold stats contribution
  simp only [union_empty,Nat.add_zero]
  rw [← sum_filter,eq]
  unfold total
  generalize family G = F
  induction F using Finset.induction_on with
  | empty => rfl
  | @insert M F h ih =>
    rw [sum_insert h,sum_insert h,ih,card_insert_of_notMem h,Nat.add_comm F.card]
    rfl

end Extrema.Small
