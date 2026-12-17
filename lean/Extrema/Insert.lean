import Extrema.Switch
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G M : Graph V} {e : Finset V}

def cut (G : Graph V) (e : Finset V) := G.filter fun f => Disjoint f e
def missFam (G : Graph V) (e : Finset V) :=
  (family G).filter fun M => ∃ f ∈ M, ∃ x ∈ e, x ∈ f

theorem adjoin (ne : e.Nonempty) (no : e ∉ G) :
    family (insert e G) = missFam G e ∪ (family (cut G e)).image (insert e) := by
  ext M
  rw [mem_family, mem_union,mem_image]
  constructor
  · intro hm
    by_cases h : e ∈ M
    · refine .inr ⟨M.erase e,mem_family.mpr ⟨?_,?_,?_⟩,insert_erase h⟩
      · intro f hf
        obtain ⟨d,m⟩ := mem_erase.mp hf
        refine mem_filter.mpr ⟨(mem_insert.mp (hm.1 m)).resolve_left d,?_⟩
        exact disjoint_left.mpr fun {x} xf xe => d (hm.2.1 _ m _ h _ xf xe)
      · exact fun f hf g hg => hm.2.1 _ (mem_of_mem_erase hf) _ (mem_of_mem_erase hg)
      · intro f hf
        obtain ⟨fg,d⟩ := mem_filter.mp hf
        obtain ⟨g,gm,x,xf,xg⟩ := hm.2.2 _ (mem_insert_of_mem fg)
        refine ⟨g,mem_erase.mpr ⟨?_,gm⟩,x,xf,xg⟩
        rintro rfl
        exact disjoint_left.mp d xf xg
    · refine .inl (mem_filter.mpr ⟨mem_family.mpr ⟨?_,hm.2.1,?_⟩,hm.2.2 _ (mem_insert_self _ _)⟩)
      · intro f hf
        exact (mem_insert.mp (hm.1 hf)).resolve_left (by rintro rfl; contradiction)
      · exact fun f hf => hm.2.2 _ (mem_insert_of_mem hf)
  · rintro (ha | ⟨N,hN,rfl⟩)
    · obtain ⟨h,block⟩ := mem_filter.mp ha
      have m := mem_family.mp h
      refine ⟨m.1.trans (subset_insert _ _),m.2.1,?_⟩
      intro f hf
      rcases mem_insert.mp hf with rfl|fg
      · exact block
      · exact m.2.2 _ fg
    · have h := mem_family.mp hN
      refine ⟨insert_subset (mem_insert_self _ _)
        ((h.1.trans (filter_subset _ _)).trans (subset_insert _ _)),?_,?_⟩
      · intro f hf g hg x xf xg
        rcases mem_insert.mp hf with rfl|fn <;> rcases mem_insert.mp hg with rfl|gn
        · rfl
        · exact (disjoint_left.mp (mem_filter.mp (h.1 gn)).2 xg xf).elim
        · exact (disjoint_left.mp (mem_filter.mp (h.1 fn)).2 xf xg).elim
        · exact h.2.1 _ fn _ gn _ xf xg
      · intro f hf
        rcases mem_insert.mp hf with rfl|fg
        · obtain ⟨x,hx⟩ := ne
          exact ⟨_,mem_insert_self _ _,x,hx,hx⟩
        by_cases d : Disjoint f e
        · obtain ⟨g,gm,x,xf,xg⟩ := h.2.2 _ (mem_filter.mpr ⟨fg,d⟩)
          exact ⟨g,mem_insert_of_mem gm,x,xf,xg⟩
        · obtain ⟨x,xf,xe⟩ := not_disjoint_iff.mp d
          exact ⟨_,mem_insert_self _ _,x,xf,xe⟩

theorem adjoin_stats (ne : e.Nonempty) (no : e ∉ G) :
    (family (insert e G)).card = (missFam G e).card + (family (cut G e)).card ∧
    total (insert e G) = (∑ M ∈ missFam G e, M.card) +
      (total (cut G e) + (family (cut G e)).card) := by
  have fresh : ∀ M ∈ family (cut G e), e ∉ M :=
    fun M h H => no (mem_filter.mp ((mem_family.mp h).1 H)).1
  have dis : Disjoint (missFam G e) ((family (cut G e)).image (insert e)) := by
    apply disjoint_left.mpr
    intro M h hm
    obtain ⟨N,_,rfl⟩ := mem_image.mp hm
    exact no ((mem_family.mp (mem_filter.mp h).1).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert e) (↑(family (cut G e)) : Set (Graph V)) := by
    intro M m N n eq
    simpa [fresh _ m,fresh _ n] using congrArg (fun s : Graph V => s.erase e) eq
  unfold total
  rw [adjoin ne no, card_union_of_disjoint dis,card_image_iff.mpr inj,sum_union dis,sum_image inj]
  simp only [sum_congr rfl (fun M hm => card_insert_of_notMem (fresh M hm)),sum_add_distrib,
    sum_const,smul_eq_mul,mul_one,and_self]

end Extrema
