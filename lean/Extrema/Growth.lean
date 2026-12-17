import Extrema.Boundary

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S T D : Graph V}
  {e f A B F : Finset V} {t : ℕ}

def share (G : Graph V) (t : ℕ) (p : Move V) : ℚ :=
  if p ∈ moves G t then 1 / ((pre G t (result p)).card : ℚ) else 0

def wt (G : Graph V) (t : ℕ) (P : Graph V) (e : Finset V) := share G t (P,e)

theorem wt_nonneg : 0 ≤ wt G t P e := by
  unfold wt share
  split
  · exact div_nonneg (by decide) (by positivity)
  · exact le_rfl

def internalEdges (G P S : Graph V) := (G \ P).filter fun e => e ⊆ verts S

def score (G : Graph V) (t : ℕ) (P S : Graph V) :=
  ∑ e ∈ internalEdges G P S, (1 + wt G t P e)

theorem link_new (hp : Full G P) (hs : S ⊆ P) (hb : B ∈ P) (out : B ∉ S)
    (he : e ∈ link G S B) :
    e ∉ internalEdges G P S ∧ e ∈ internalEdges G P (insert B S) := by
  obtain ⟨eg,x,xs,y,yb,rfl⟩ := mem_filter.mp he
  have yo := hp.mat.outside hs hb out yb
  have ep : ({x,y} : Finset V) ∉ P := by
    intro ep
    obtain ⟨a,ma,xa⟩ := mem_verts.mp xs
    have eq := hp.mat _ ep _ (hs ma) x (by simp) xa
    exact yo (mem_verts.mpr ⟨a,ma,by rw [← eq];simp⟩)
  refine ⟨fun h => yo ((mem_filter.mp h).2 (by simp)),mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨eg,ep⟩,insert_subset ?_ (singleton_subset_iff.mpr ?_)⟩⟩
  · exact verts_mono (subset_insert B S) xs
  · exact mem_verts.mpr ⟨_,mem_insert_self _ _,yb⟩

theorem gain (hp : Full G P) (hs : S ⊆ P) (hb : B ∈ P) (out : B ∉ S)
    (sub : T ⊆ link G S B) :
    score G t P S + (∑ e ∈ T, (1 + wt G t P e)) ≤ score G t P (insert B S) := by
  have d : Disjoint (internalEdges G P S) T :=
    disjoint_left.mpr fun {_} he ht => (link_new hp hs hb out (sub ht)).1 he
  unfold score
  rw [← sum_union d]
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    rcases mem_union.mp he with hi | ht
    · obtain ⟨eg,s⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨eg,s.trans (verts_mono (subset_insert B S))⟩
    · exact (link_new hp hs hb out (sub ht)).2
  · intro i _ _
    exact add_nonneg (by decide) wt_nonneg

theorem gain_one (hp : Full G P) (hs : S ⊆ P) (hb : B ∈ P) (out : B ∉ S)
    (he : e ∈ link G S B) :
    score G t P S + (1 + wt G t P e) ≤ score G t P (insert B S) := by
  simpa only [sum_singleton] using gain (t := t) hp hs hb out (singleton_subset_iff.mpr he)

theorem gain_two (hp : Full G P) (hs : S ⊆ P) (hb : B ∈ P) (out : B ∉ S)
    (he : e ∈ link G S B) (hf : f ∈ link G S B) (ne : e ≠ f) :
    score G t P S + (2 + wt G t P e) ≤ score G t P (insert B S) := by
  have h := gain (t := t) hp hs hb out (insert_subset he (singleton_subset_iff.mpr hf))
  rw [sum_insert (by simpa using ne : e ∉ ({f} : Graph V)),sum_singleton] at h
  linarith [show 0 ≤ wt G t P f from wt_nonneg]

def frontier (G P S : Graph V) := (P \ S).biUnion fun B => link G S B

/-- Adding B makes each remaining member of the fan incident with two
distinct internal edges, one of which belonged to the original frontier. -/
theorem fan_gain (hp : Full G P) (hs : S ⊆ P) (hb : B ∈ P) (out : B ∉ S)
    (small : ∀ f ∈ frontier G P S, wt G t P e ≤ wt G t P f)
    (sub : D ⊆ fan G P S B) :
    score G t P (insert B S) + D.card * (2 + wt G t P e) ≤
      score G t P (D ∪ insert B S) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert F D fresh ih =>
    obtain ⟨fmem,dsub⟩ := insert_subset_iff.mp sub
    obtain ⟨fout,ne,⟨g,hg⟩,⟨j,hj⟩⟩ := mem_filter.mp fmem
    obtain ⟨fp,fo⟩ := mem_sdiff.mp fout
    have ssub : D ∪ insert B S ⊆ P := by
      refine union_subset ?_ (insert_subset hb hs)
      exact fun _ hx => (mem_sdiff.mp (mem_filter.mp (dsub hx)).1).1
    have no : F ∉ D ∪ insert B S := by simp [fresh,ne,fo]
    have gsmall := small g (mem_biUnion.mpr ⟨_,fout,hg⟩)
    obtain ⟨gg,x,hx,y,hy,rfl⟩ := mem_filter.mp hg
    obtain ⟨jg,u,hu,v,hv,rfl⟩ := mem_filter.mp hj
    have ub : u ∈ B := by simpa [verts] using hu
    have ux := hp.mat.outside hs hb out ub
    have uy : u ≠ y := by
      intro eq
      exact ne (hp.mat _ fp _ hb u (eq.symm ▸ hy) ub)
    have diff : ({x,y} : Finset V) ≠ {u,v} := by
      intro eq
      have hh : u ∈ ({x,y} : Finset V) := by rw [eq];simp
      simp [uy] at hh
      exact ux (hh.symm ▸ hx)
    have xnew := verts_mono (show S ⊆ D ∪ insert B S from
        fun _ h => mem_union.mpr (.inr (mem_insert_of_mem h))) hx
    have unew : u ∈ verts (D ∪ insert B S) := mem_verts.mpr ⟨B,by simp,ub⟩
    have step := gain_two (t := t) hp ssub fp no (link_in gg xnew hy) (link_in jg unew hv) diff
    rw [card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one, insert_union]
    linarith [ih dsub]

end Extrema
