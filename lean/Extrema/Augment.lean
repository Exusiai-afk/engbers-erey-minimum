import Extrema.Tricyclic
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {M N G : Graph V} {x y : V}

theorem Matching.coverSize (mat : Matching M) (hs : Simple G) (sub : M ⊆ G) :
    (verts M).card = 2*M.card := by
  have pair : (M : Set (Finset V)).PairwiseDisjoint id :=
    fun e he f hf ne => disjoint_left.mpr fun {x} xe xf => ne (mat e he f hf x xe xf)
  rw [verts,card_biUnion pair]
  simp only [id_eq]
  rw [sum_congr rfl (fun e he => hs e (sub he)),sum_const,smul_eq_mul,Nat.mul_comm]

theorem Matching.erase_edge (mat : Matching M) {e : Finset V} :
    Matching (M.erase e) := fun _ h _ g => mat _ (mem_of_mem_erase h) _ (mem_of_mem_erase g)

theorem Matching.add_edge (mat : Matching M) (hx : x ∉ verts M) (hy : y ∉ verts M) :
    Matching (insert {x,y} M) := by
  have free : ∀ f ∈ M, ∀ a ∈ f, a ∉ ({x,y} : Finset V) := by
    intro f hf a ha h
    have := mem_verts.mpr ⟨_,hf,ha⟩
    simp at h
    grind
  intro e he f hf a ae af
  rcases mem_insert.mp he with rfl|em <;> rcases mem_insert.mp hf with rfl|fm
  · rfl
  · exact (free f fm a af ae).elim
  · exact (free e em a ae af).elim
  · exact mat _ em _ fm _ ae af

/-- Augment by one and keep all previously covered vertices. Removing one
edge from each matching reduces the problem. Restore the old edge if its
other endpoint is free, and the new edge otherwise. -/
theorem augment_one (hs : Simple G) (ms : M ⊆ G) (ns : N ⊆ G)
    (mm : Matching M) (nm : Matching N) (lt : M.card < N.card) :
    ∃ R ⊆ M ∪ N, Matching R ∧ R.card = M.card+1 ∧ verts M ⊆ verts R := by
  induction M using Finset.strongInductionOn generalizing N with
  | _ M ih =>
    have diff : ¬ verts N ⊆ verts M := by
      intro sub
      have h := card_le_card sub
      rw [nm.coverSize hs ns,mm.coverSize hs ms] at h
      omega
    obtain ⟨x,xn,xm⟩ := not_subset.mp diff
    obtain ⟨e,en,xe⟩ := mem_verts.mp xn
    obtain ⟨y,xy,rfl⟩ := hs.pair (ns en) xe
    by_cases ym : y ∈ verts M
    · obtain ⟨f,fm,yf⟩ := mem_verts.mp ym
      obtain ⟨z,yz,rfl⟩ := hs.pair (ms fm) yf
      have lt' : (M.erase {y,z}).card < (N.erase {x,y}).card := by
        have := card_pos.mpr (show M.Nonempty from ⟨_,fm⟩)
        rw [card_erase_of_mem fm,card_erase_of_mem en]
        omega
      obtain ⟨R,sub,mr,cr,keep⟩ := ih _ (erase_ssubset fm)
        ((erase_subset _ _).trans ms) ((erase_subset _ _).trans ns)
        mm.erase_edge nm.erase_edge lt'
      have inc : R ⊆ M ∪ N := sub.trans (union_subset_union (erase_subset _ _) (erase_subset _ _))
      have c : R.card = M.card := by
        rw [cr,card_erase_of_mem fm,Nat.sub_add_cancel (card_pos.mpr ⟨_,fm⟩)]
      have outside : x ∉ verts R ∧ y ∉ verts R := by
        constructor <;> intro h
        · obtain ⟨g,hg,xg⟩ := mem_verts.mp h
          rcases mem_union.mp (sub hg) with a|b
          · exact xm (mem_verts.mpr ⟨g,mem_of_mem_erase a,xg⟩)
          exact (mem_erase.mp b).1 (nm _ (mem_of_mem_erase b) _ en _ xg (by simp))
        · obtain ⟨g,hg,yg⟩ := mem_verts.mp h
          rcases mem_union.mp (sub hg) with a|b
          · exact (mem_erase.mp a).1 (mm _ (mem_of_mem_erase a) _ fm _ yg (by simp))
          exact (mem_erase.mp b).1 (nm _ (mem_of_mem_erase b) _ en _ yg (by simp))
      have prior : verts M ⊆ {y,z} ∪ verts R := by
        intro a ha
        obtain ⟨g,hg,ag⟩ := mem_verts.mp ha
        by_cases eq : g = {y,z}
        · exact mem_union_left _ (eq ▸ ag)
        exact mem_union_right _ (keep (mem_verts.mpr ⟨_,mem_erase.mpr ⟨eq,hg⟩,ag⟩))
      by_cases zr : z ∈ verts R
      · refine ⟨_,insert_subset (mem_union_right M en) inc,mr.add_edge outside.1 outside.2,
          by rw [card_insert_of_notMem (fresh_pair outside.1 _),c],?_⟩
        intro a ha
        have h := prior ha
        simp only [verts,biUnion_insert,id_eq,mem_union,mem_insert,mem_singleton] at h zr ⊢
        grind
      · refine ⟨_,insert_subset (mem_union_left N fm) inc,mr.add_edge outside.2 zr,
          by rw [card_insert_of_notMem (fresh_pair outside.2 _),c],?_⟩
        simpa [verts] using prior
    · exact ⟨_,insert_subset (mem_union_right M en) subset_union_left,mm.add_edge xm ym,
        card_insert_of_notMem (fresh_pair xm _),verts_mono (subset_insert _ _)⟩

end Extrema
