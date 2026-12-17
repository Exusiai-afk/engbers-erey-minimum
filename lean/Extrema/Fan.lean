import Extrema.Tight

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S T : Graph V} {t : ℕ}
    {A B C e f : Finset V} {x y a b : V}

namespace Frame
variable (q : Frame G t P)
include q

/-- Two links into C from distinct parts cost strictly more than two,
even after reserving the weight of the first link. -/
theorem bonus (sp : S ⊆ P) (bp : B ∈ P) (bo : B ∉ S)
    (cp : C ∈ P) (co : C ∉ T) (tp : T ⊆ P) (st : S ⊆ T) (bt : B ∈ T)
    (he : e ∈ link G S C) (hf : f ∈ link G {B} C) :
    score G t P T + (2 + wt G t P e) < score G t P (insert C T) := by
  have neq := link_distinct q.full sp bp bo cp (fun h => co (st h)) he hf
  have et := link_mono st he
  have ft := link_mono (singleton_subset_iff.mpr bt) hf
  rcases eq_or_lt_of_le (wt_nonneg (G:=G) (t:=t) (P:=P) (e:=f)) with z|pos
  · obtain ⟨j,hj,fj⟩ := q.partner (singleton_subset_iff.mpr bp) cp
      (fun h => co (singleton_subset_iff.mpr bt h)) hf z.symm
    have ej := link_distinct q.full sp bp bo cp (fun h => co (st h)) he hj
    have jt := link_mono (singleton_subset_iff.mpr bt) hj
    have h := gain (t:=t) q.full tp cp co
      (insert_subset et (insert_subset ft (singleton_subset_iff.mpr jt)))
    rw [sum_insert (by simp [neq,ej] : e ∉ ({f,j} : Graph V)),
      sum_insert (by simp [fj] : f ∉ ({j} : Graph V)),sum_singleton] at h
    linarith [show 0 ≤ wt G t P j from wt_nonneg]
  · linarith [gain_both (t:=t) q.full tp cp co et ft neq]

theorem no_fan (sp : S ⊆ P) (good : Good G t P S) (bp : B ∈ P) (bo : B ∉ S)
    (he : e ∈ link G S B) (small : ∀ f ∈ frontier G P S, wt G t P e ≤ wt G t P f)
    (pay : 1 ≤ (((fan G P S B).card:ℚ)+1)*wt G t P e) :
    fan G P S B = ∅ := by
  apply eq_empty_of_forall_notMem
  intro C hC
  let D := (fan G P S B).erase C
  let T := D ∪ insert B S
  have ds : D ⊆ fan G P S B := erase_subset _ _
  have tp : T ⊆ P := union_subset
    (fun _ m => (mem_sdiff.mp (mem_filter.mp (ds m)).1).1) (insert_subset bp sp)
  have st : S ⊆ T := fun _ h => mem_union_right _ (mem_insert_of_mem h)
  have bt : B ∈ T := mem_union_right _ (mem_insert_self _ _)
  obtain ⟨out,ne,⟨g,hg⟩,⟨j,hj⟩⟩ := mem_filter.mp hC
  obtain ⟨cp,cs⟩ := mem_sdiff.mp out
  have co : C ∉ T := by simp [T,D,ne,cs]
  have bonus' := q.bonus sp bp bo cp co tp st bt hg hj
  have ge := small g (mem_biUnion.mpr ⟨C,out,hg⟩)
  have fst := gain_one (t:=t) q.full sp bp bo he
  have rest : score G t P (insert B S) + D.card * (2+wt G t P e) ≤ score G t P T :=
    fan_gain q.full sp bp bo small ds
  have dis : Disjoint D (insert B S) := by
    apply disjoint_left.mpr
    intro f m h
    obtain ⟨u,n,_⟩ := mem_filter.mp (ds m)
    exact (mem_sdiff.mp u).2 ((mem_insert.mp h).resolve_left n)
  have card : T.card = D.card + (S.card+1) := by
    rw [show T = D ∪ insert B S from rfl,card_union_of_disjoint dis,card_insert_of_notMem bo]
  have size : (fan G P S B).card = D.card+1 := (card_erase_add_one hC).symm
  have end' := q.cap (insert_subset cp tp) (insert_nonempty _ _)
  rw [card_insert_of_notMem co,card] at end'
  rw [size] at pay
  push_cast at end' pay
  unfold Good at good
  linarith

theorem narrow_unit (sp : S ⊆ P) (good : Good G t P S) (narrow : Narrow G P S)
    (bp : B ∈ P) (bo : B ∉ S) (he : e ∈ link G S B) :
    1 ≤ wt G t P e := by
  obtain ⟨f,hf,small⟩ := exists_min_image (frontier G P S) (wt G t P)
    ⟨_,mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨bp,bo⟩,he⟩⟩
  apply le_trans _ (small e (mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨bp,bo⟩,he⟩))
  obtain ⟨F,fo,fl⟩ := mem_biUnion.mp hf
  obtain ⟨fp,out⟩ := mem_sdiff.mp fo
  obtain ⟨eg,x,xs,y,yb,rfl⟩ := mem_filter.mp fl
  obtain ⟨H,hS,xc⟩ := mem_verts.mp xs
  obtain ⟨a,_,rfl⟩ := q.simple.pair (q.full.sub (sp hS)) xc
  obtain ⟨b,_,rfl⟩ := q.simple.pair (q.full.sub fp) yb
  have cut : Boundary G P S x a y b := ⟨q.simple,q.full,sp,hS,fp,out,eg,narrow⟩
  have pay := cut.pay q.order q.pl
  have no := q.no_fan sp good fp out (link_in eg xs yb) small pay
  simpa [no] using pay

end Frame
end Extrema
