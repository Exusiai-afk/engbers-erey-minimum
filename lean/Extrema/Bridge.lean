import Extrema.Fan
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S T : Graph V} {t : ℕ}
    {A B C e f : Finset V} {x y a b : V}

/-- A single edge across a cut with an even number of vertices on one side. -/
def Bridge (G : Graph V) (e : Finset V) : Prop :=
  ∃ X : Finset V, X ⊆ verts G ∧ Even X.card ∧
    (∃ i ∈ X, ∃ j ∉ X, e = {i,j}) ∧
    ∀ i ∈ X, ∀ j ∉ X, ({i,j} : Finset V) ∈ G → ({i,j} : Finset V) = e

theorem Bridge.excluded (br : Bridge G e) (hs : Simple G) (hp : Full G P) : e ∉ P := by
  obtain ⟨X,xg,⟨k,ck⟩,⟨i,ix,j,jx,rfl⟩,unique⟩ := br
  intro ep
  let R := P.filter (fun f => f ⊆ X)
  have sub : R ⊆ P := filter_subset _ _
  have mr : Matching R := fun _ h _ g => hp.mat _ (sub h) _ (sub g)
  have vs : verts R = X.erase i := by
    ext z
    constructor
    · intro hz
      obtain ⟨f,hf,zf⟩ := mem_verts.mp hz
      have inc := (mem_filter.mp hf).2
      refine mem_erase.mpr ⟨?_,inc zf⟩
      rintro rfl
      have eq := hp.mat f (sub hf) _ ep _ zf (by simp)
      exact jx (inc (by rw [eq];simp))
    · intro hz
      obtain ⟨ne,zx⟩ := mem_erase.mp hz
      obtain ⟨f,hf,zf⟩ := mem_verts.mp (hp.cover (xg zx))
      obtain ⟨u,_,rfl⟩ := hs.pair (hp.sub hf) zf
      have ux : u ∈ X := by
        by_contra no
        have eq := unique _ zx _ no (hp.sub hf)
        exact swap_ne ne (by grind) eq
      exact mem_verts.mpr ⟨_,mem_filter.mpr ⟨hf,insert_subset zx (singleton_subset_iff.mpr ux)⟩,
        by simp⟩
  have h := mr.coverSize hs (sub.trans hp.sub)
  rw [vs,card_erase_of_mem ix] at h
  have := card_pos.mpr (show X.Nonempty from ⟨_,ix⟩)
  omega

namespace Frame
variable (q : Frame G t P)
include q

theorem separate (ap : A ∈ P) (bp : B ∈ P) (diff : A ≠ B)
    (he : e ∈ link G {A} B) (pos : wt G t P e ≠ 0) : Bridge G e ∧ 1 ≤ wt G t P e := by
  classical
  let sets := P.powerset.filter fun S => A ∈ S ∧ B ∉ S ∧ Good G t P S
  have base : {A} ∈ sets := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ap),
    mem_singleton_self _,by simp [Ne.symm diff],one_good _ _ _ _⟩
  obtain ⟨S,hS,best⟩ := exists_max_image sets Finset.card ⟨_,base⟩
  obtain ⟨sp,as',bo,good⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp sp
  have es := link_mono (singleton_subset_iff.mpr as') he
  have unique : ∀ f ∈ link G S B, f = e := by
    intro f hf
    by_contra ne
    exact pos (q.parallel sub good bp bo es hf (Ne.symm ne))
  have block : ∀ C ∈ P, C ∉ S → C ≠ B → ¬Good G t P (insert C S) := by
    intro C cp co cb g
    have larger : insert C S ∈ sets := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset cp sub),mem_insert_of_mem as',by simp [bo,Ne.symm cb],g⟩
    have := best _ larger
    rw [card_insert_of_notMem co] at this
    omega
  have narrow : Narrow G P S := by
    intro C cp co f hf j hj
    by_cases cb : C = B
    · subst C; exact (unique _ hf).trans (unique _ hj).symm
    by_contra fj
    apply block C cp co cb
    have step := gain_two (t:=t) q.full sub cp co hf hj fj
    unfold Good at *
    rw [card_insert_of_notMem co,Nat.cast_add,Nat.cast_one]
    linarith [show 0 ≤ wt G t P f from wt_nonneg]
  refine ⟨?_,q.narrow_unit sub good narrow bp bo es⟩
  have mat : Matching S := fun _ h _ g => q.full.mat _ (sub h) _ (sub g)
  refine ⟨verts S,verts_mono (sub.trans q.full.sub),
    ⟨S.card,by rw [mat.coverSize q.simple (sub.trans q.full.sub),two_mul]⟩,?_,?_⟩
  · obtain ⟨_,x,xs,y,yb,eq⟩ := mem_filter.mp es
    exact ⟨x,xs,y,q.full.mat.outside sub bp bo yb,eq⟩
  · intro x xs y yo eg
    obtain ⟨C,cp,yc⟩ := mem_verts.mp (q.full.cover (mem_verts.mpr ⟨_,eg,show y ∈ ({x,y} : Finset V) by simp⟩))
    have co : C ∉ S := fun cs => yo (mem_verts.mpr ⟨_,cs,yc⟩)
    have hl := link_in eg xs yc
    by_cases cb : C = B
    · exact unique _ (cb ▸ hl)
    exact (block C cp co cb (by
      have step := gain_one (t:=t) q.full sub cp co hl
      have pay := q.narrow_unit sub good narrow cp co hl
      unfold Good at *
      rw [card_insert_of_notMem co,Nat.cast_add,Nat.cast_one]
      linarith)).elim

theorem split_edge (pa : ({x,a} : Finset V) ∈ P) (pb : ({y,b} : Finset V) ∈ P)
    (ne : ({x,a} : Finset V) ≠ {y,b}) (eg : ({x,y} : Finset V) ∈ G) :
    Bridge G {x,y} ∨ ({a,b} : Finset V) ∈ G := by
  by_cases z : wt G t P {x,y} = 0
  · exact .inr (q.opposite pa pb ne eg z)
  exact .inl (q.separate pa pb ne (link_in eg (by simp [verts]) (by simp)) z).1

end Frame
end Extrema
