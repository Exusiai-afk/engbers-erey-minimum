import Extrema.Even
import Extrema.Augment

/-! Local consequences of equality in the weighted count. -/
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S T : Graph V} {t : ℕ}
    {A B C e f : Finset V} {x y a b : V}

structure Win (G : Graph V) (t : ℕ) : Prop extends Tri G (2*t) where
  big : 6 ≤ t
  sat : (t-3)*(level G t).card = (family G).card

structure Frame (G : Graph V) (t : ℕ) (P : Graph V) : Prop extends Win G t where
  pl : P ∈ level G t

theorem Win.frame (w : Win G t) : ∃ P, Frame G t P := by
  have pos := family_pos w.simple
  rw [← w.sat] at pos
  obtain ⟨P,hP⟩ := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  exact ⟨P,w,hP⟩

theorem one_good (G : Graph V) (t : ℕ) (P : Graph V) (A : Finset V) :
    Good G t P {A} := by
  have nz : 0 ≤ score G t P {A} := sum_nonneg fun _ _ => add_nonneg (by decide) wt_nonneg
  unfold Good
  rw [card_singleton,Nat.cast_one]
  linarith

theorem link_mono (sub : S ⊆ T) : link G S B ⊆ link G T B := by
  intro e h
  obtain ⟨eg,x,xs,y,yb,rfl⟩ := mem_filter.mp h
  exact link_in eg (verts_mono sub xs) yb

theorem link_distinct (hp : Full G P) (sp : S ⊆ P) (bp : B ∈ P) (bo : B ∉ S)
    (cp : C ∈ P) (co : C ∉ S) (he : e ∈ link G S C) (hf : f ∈ link G {B} C) : e ≠ f := by
  obtain ⟨_,x,xs,y,yc,rfl⟩ := mem_filter.mp he
  obtain ⟨_,u,ub,v,vc,rfl⟩ := mem_filter.mp hf
  have ux := hp.mat.outside sp bp bo (show u ∈ B by simpa [verts] using ub)
  have vx := hp.mat.outside sp cp co vc
  exact swap_ne (by grind) (by grind)

theorem gain_both (hp : Full G P) (sp : S ⊆ P) (bp : B ∈ P) (bo : B ∉ S)
    (he : e ∈ link G S B) (hf : f ∈ link G S B) (ne : e ≠ f) :
    score G t P S + (2 + wt G t P e + wt G t P f) ≤ score G t P (insert B S) := by
  have h := gain (t := t) hp sp bp bo (insert_subset he (singleton_subset_iff.mpr hf))
  rw [sum_insert (by simpa using ne : e ∉ ({f} : Graph V)),sum_singleton] at h
  linarith

namespace Frame
variable (q : Frame G t P)
include q

theorem full : Full G P := full_of_level q.simple q.order q.pl
theorem pc : P.card = t := (mem_level.mp q.pl).2

theorem row : ∑ e ∈ G, wt G t P e = ((t-1-3 : ℕ) : ℚ) :=
  tight_rows q.simple q.connected q.order (by rw [q.edges]) (by have := q.big; omega) q.sat q.pl

/-- A surplus on any nonempty region would propagate to the entire row. -/
theorem cap (sp : S ⊆ P) (ne : S.Nonempty) :
    score G t P S + 2 ≤ 2*(S.card:ℚ) := by
  let δ := 2*(S.card:ℚ) - score G t P S
  have h := propagate q.simple q.connected q.order q.pl sp ne
    (δ:=δ) (by unfold Rich δ; linarith)
  have eq : internalEdges G P P = G \ P := by
    apply filter_true_of_mem
    intro e he x hx
    exact q.full.cover (mem_verts.mpr ⟨_,(mem_sdiff.mp he).1,hx⟩)
  have sub : ∑ e ∈ G \ P, wt G t P e ≤ ∑ e ∈ G, wt G t P e :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => wt_nonneg)
  have big := q.big
  rw [q.row] at sub
  have e1 : G.card - P.card = t+2 := by rw [q.edges,q.pc]; omega
  have e2 : (t-1-3)+4 = t := by omega
  have e3 : ((t-1-3:ℕ):ℚ)+4 = (t:ℚ) := by exact_mod_cast e2
  unfold Rich score at h
  rw [eq,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset q.full.sub,
      e1,q.pc,Nat.cast_add] at h
  unfold δ at h
  norm_num at h
  linarith

theorem parallel (sp : S ⊆ P) (good : Good G t P S) (bp : B ∈ P) (bo : B ∉ S)
    (he : e ∈ link G S B) (hf : f ∈ link G S B) (ne : e ≠ f) : wt G t P e = 0 := by
  have bound := q.cap (insert_subset bp sp) (insert_nonempty _ _)
  rw [card_insert_of_notMem bo,Nat.cast_add,Nat.cast_one] at bound
  unfold Good at good
  linarith [gain_two (t:=t) q.full sp bp bo he hf ne,show 0 ≤ wt G t P e from wt_nonneg]

theorem opposite (pa : ({x,a} : Finset V) ∈ P) (pb : ({y,b} : Finset V) ∈ P)
    (ne : ({x,a} : Finset V) ≠ {y,b}) (eg : ({x,y} : Finset V) ∈ G)
    (z : wt G t P {x,y} = 0) : ({a,b} : Finset V) ∈ G := by
  by_contra miss
  obtain ⟨m,c,_⟩ := flip_facts q.simple q.full pa pb ne eg miss
  have no : ({x,y} : Finset V) ∉ P := fun ep => ne
    ((q.full.mat _ pa _ ep x (by simp) (by simp)).trans
      (q.full.mat _ ep _ pb y (by simp) (by simp)))
  have mt : (P,({x,y} : Finset V)) ∈ moves G t := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨q.pl,eg⟩,no,mem_level.mpr ⟨m,?_⟩⟩
    rw [q.pc] at c
    change (flipEdge P {x,y}).card = t-1
    omega
  have nz := card_pos.mpr (show (pre G t (flipEdge P {x,y})).Nonempty from
    ⟨_,mem_filter.mpr ⟨mt,rfl⟩⟩)
  unfold wt share at z
  rw [if_pos mt] at z
  change 1 / ((pre G t (flipEdge P {x,y})).card : ℚ) = 0 at z
  exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr nz.ne') z

theorem partner (sp : S ⊆ P) (bp : B ∈ P) (bo : B ∉ S)
    (he : e ∈ link G S B) (z : wt G t P e = 0) :
    ∃ f ∈ link G S B, e ≠ f := by
  obtain ⟨eg,x,xs,y,yb,rfl⟩ := mem_filter.mp he
  obtain ⟨A,as',xa⟩ := mem_verts.mp xs
  obtain ⟨a,xne,rfl⟩ := q.simple.pair (q.full.sub (sp as')) xa
  obtain ⟨b,_,rfl⟩ := q.simple.pair (q.full.sub bp) yb
  have ag := q.opposite (sp as') bp (by rintro eq;exact bo (eq ▸ as')) eg z
  have xb := q.full.mat.outside sp bp bo (show b ∈ ({y,b} : Finset V) by simp)
  exact ⟨_,link_in ag (mem_verts.mpr ⟨_,as',by simp⟩) (by simp),swap_ne xne (by grind)⟩

end Frame
end Extrema
