import Extrema.Bridge
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S T : Graph V} {t : ℕ}
    {A B C e f : Finset V} {x y a b : V}


omit [DecidableEq V] in
theorem apart (mat : Matching P) (pa : A ∈ P) (pb : B ∈ P) (ne : A ≠ B)
    (xa : x ∈ A) (yb : y ∈ B) : x ≠ y := by
  rintro rfl
  exact ne (mat _ pa _ pb _ xa yb)

namespace Frame
variable (q : Frame G t P)
include q

theorem endpoints (pa : ({x,a} : Finset V) ∈ P) : x ≠ a := by
  have := q.simple _ (q.full.sub pa)
  rintro rfl
  simp at this

theorem turn (pa : ({x,a} : Finset V) ∈ P) (pb : ({y,b} : Finset V) ∈ P)
    (ne : ({x,a} : Finset V) ≠ {y,b}) (eg : ({x,y} : Finset V) ∈ G)
    (fg : ({a,b} : Finset V) ∈ G) :
    ∃ R, Frame G t R ∧ ({x,y} : Finset V) ∈ R ∧ ({a,b} : Finset V) ∈ R ∧
      ∀ C ∈ P, C ≠ {x,a} → C ≠ {y,b} → C ∈ R := by
  let L : Graph V := P.erase {x,a} |>.erase {y,b}
  let R : Graph V := insert {x,y} (insert {a,b} L)
  have keep : ∀ C ∈ P, C ≠ {x,a} → C ≠ {y,b} → C ∈ L :=
    fun C cp ca cb => mem_erase.mpr ⟨cb,mem_erase.mpr ⟨ca,cp⟩⟩
  have sub : L ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have mat : Matching L := q.full.mat.erase_edge.erase_edge
  have oa {z : V} (hz : z ∈ ({x,a} : Finset V)) : z ∉ verts L := q.full.mat.outside sub pa (by simp [L]) hz
  have ob {z : V} (hz : z ∈ ({y,b} : Finset V)) : z ∉ verts L := q.full.mat.outside sub pb (by simp [L]) hz
  have xo := oa (show x ∈ ({x,a} : Finset V) by simp)
  have ao := oa (show a ∈ ({x,a} : Finset V) by simp)
  have yo := ob (show y ∈ ({y,b} : Finset V) by simp)
  have bo := ob (show b ∈ ({y,b} : Finset V) by simp)
  have xb : x ≠ b := apart q.full.mat pa pb ne (by simp) (by simp)
  have ya : y ≠ a := apart q.full.mat pb pa ne.symm (by simp) (by simp)
  have mr : Matching R := (mat.add_edge ao bo).add_edge
    (by simpa [verts,q.endpoints pa,xb] using xo)
    (by simpa [verts,q.endpoints pb,ya] using yo)
  have rs : R ⊆ G := insert_subset eg (insert_subset fg (sub.trans q.full.sub))
  have cr : R.card = t := by
    have d : ({x,y} : Finset V) ∉ insert {a,b} L := by
      exact fresh_pair (by simpa [verts,q.endpoints pa,xb] using xo) _
    unfold R
    rw [card_insert_of_notMem d,card_insert_of_notMem (fresh_pair ao _)]
    unfold L
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,pb⟩),card_erase_of_mem pa,q.pc]
    have := q.big
    omega
  have vs := eq_of_subset_of_card_le (verts_mono rs) (by
    rw [mr.coverSize q.simple rs,cr,q.order])
  have mx : Maximal G R := by
    refine ⟨rs,mr,?_⟩
    intro f hf
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < f.card by rw [q.simple _ hf];decide)
    obtain ⟨e,he,ze⟩ := mem_verts.mp (vs.ge (mem_verts.mpr ⟨_,hf,hz⟩))
    exact ⟨e,he,z,hz,ze⟩
  exact ⟨R,⟨q.toWin,mem_level.mpr ⟨mx,cr⟩⟩,mem_insert_self _ _,mem_insert_of_mem
    (mem_insert_self _ _),fun C cp ca cb => mem_insert_of_mem (mem_insert_of_mem (keep C cp ca cb))⟩

theorem no_triangle (ap : A ∈ P) (bp : B ∈ P) (cp : C ∈ P)
    (ab : A ≠ B) (ca : C ≠ A) (cb : C ≠ B)
    (he : e ∈ link G {A} B) (hf : f ∈ link G {A} B) (ne : e ≠ f)
    {g j : Finset V} (hg : g ∈ link G {A} C) (hj : j ∈ link G {B} C) : False := by
  have bo : B ∉ ({A} : Graph V) := by simp [ab.symm]
  have co : C ∉ ({B,A} : Graph V) := by simp [ca,cb]
  have sp := singleton_subset_iff.mpr ap
  have tp := insert_subset bp sp
  have first := gain_two (t:=t) q.full sp bp bo he hf ne
  have more := q.bonus sp bp bo cp co tp (subset_insert B {A}) (mem_insert_self _ _) hg hj
  have bound := q.cap (insert_subset cp tp) (insert_nonempty _ _)
  rw [card_insert_of_notMem co,card_pair ab.symm] at bound
  norm_num at bound
  have nz : 0 ≤ score G t P {A} := sum_nonneg fun _ _ => add_nonneg (by decide) wt_nonneg
  linarith [show 0 ≤ wt G t P e from wt_nonneg,show 0 ≤ wt G t P g from wt_nonneg]

/-- Rotating one square precludes a second square incident to either pair. -/
theorem only_partner {u v : V} (pa : ({x,a} : Finset V) ∈ P) (pb : ({y,b} : Finset V) ∈ P)
    (pc : ({u,v} : Finset V) ∈ P) (ab : ({x,a} : Finset V) ≠ {y,b})
    (ac : ({x,a} : Finset V) ≠ {u,v}) (e : ({x,y} : Finset V) ∈ G)
    (f : ({a,b} : Finset V) ∈ G) (g : ({x,u} : Finset V) ∈ G)
    (j : ({a,v} : Finset V) ∈ G) : ({u,v} : Finset V) = {y,b} := by
  by_contra cb
  obtain ⟨R,r,ra,rb,keep⟩ := q.turn pa pb ab e f
  have rc := keep _ pc ac.symm cb
  have xx : x ∉ ({u,v} : Finset V) := fun h => ac (q.full.mat _ pa _ pc x (by simp) h)
  have aa : a ∉ ({u,v} : Finset V) := fun h => ac (q.full.mat _ pa _ pc a (by simp) h)
  have d : ({x,y} : Finset V) ≠ {a,b} :=
    swap_ne (q.endpoints pa) (apart q.full.mat pa pb ab (by simp) (by simp))
  exact r.no_triangle ra rb rc d (by intro h; exact xx (by rw [h];simp))
    (by intro h;exact aa (by rw [h];simp))
    (link_in (q.full.sub pa) (by simp [verts]) (by simp))
    (link_in (q.full.sub pb) (by simp [verts]) (by simp)) ab
    (link_in g (by simp [verts]) (by simp)) (link_in j (by simp [verts]) (by simp))

end Frame
end Extrema
