import Extrema.Bridge
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S T : Graph V} {t : ℕ}
    {A B C e f : Finset V} {x y a b : V}


open scoped Classical in
theorem extend_two (hs : Simple G) (eg : e ∈ G) (fg : f ∈ G) (dis : Disjoint e f) :
    ∃ M, Maximal G M ∧ e ∈ M ∧ f ∈ M := by
  classical
  let L := G.powerset.filter fun M => Matching M ∧ e ∈ M ∧ f ∈ M
  have two : Matching ({e,f} : Graph V) := by
    intro i hi j hj z zi zj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · rfl
    · exact (disjoint_left.mp dis zi zj).elim
    · exact (disjoint_left.mp dis zj zi).elim
    · rfl
  have base : ({e,f} : Graph V) ∈ L := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset eg (singleton_subset_iff.mpr fg)),two,by simp⟩
  obtain ⟨M,hm,best⟩ := exists_max_image L Finset.card ⟨_,base⟩
  obtain ⟨sub,mat,em,fm⟩ := mem_filter.mp hm
  refine ⟨M,(maximal_iff hs).mpr ⟨mem_powerset.mp sub,mat,?_⟩,em,fm⟩
  intro N mn ng nm
  exact (eq_of_subset_of_card_le mn (best N (mem_filter.mpr
    ⟨mem_powerset.mpr ng,nm,mn em,mn fm⟩))).symm

namespace Win
variable (w : Win G t)
include w

theorem levels :
    family G = level G t ∪ level G (t-1) ∧
    (level G (t-1)).card = (t-1-3)*(level G t).card :=
  saturated_levels w.simple w.connected w.order (by rw [w.edges]) (by have := w.big;omega) w.sat

theorem reached {Q : Graph V} (m : Q ∈ level G (t-1)) :
    ∃ p ∈ moves G t, result p = Q := by
  by_contra no
  have eq : (∑ P ∈ level G t, ∑ e ∈ G, wt G t P e) = ∑ m ∈ moves G t, share G t m := by
    change (∑ P ∈ level G t, ∑ e ∈ G, share G t (P,e)) = _
    rw [← sum_product]
    symm
    apply sum_subset (filter_subset _ _)
    intro m _ no
    exact if_neg no
  have into : ∀ m ∈ moves G t, result m ∈ (level G (t-1)).erase Q :=
    fun m h => mem_erase.mpr ⟨fun eq => no ⟨m,h,eq⟩,(mem_filter.mp h).2.2⟩

  have le : (∑ P ∈ level G t, ∑ e ∈ G, wt G t P e) ≤ (((level G (t-1)).erase Q).card : ℚ) := by
    rw [eq,← sum_fiberwise_of_maps_to into]
    calc
      _ ≤ ∑ _Q ∈ (level G (t-1)).erase Q, (1:ℚ) := by
        apply sum_le_sum
        intro Q _
        change ∑ m ∈ pre G t Q, share G t m ≤ _
        by_cases empty : pre G t Q = ∅
        · simp [empty]
        have nz : ((pre G t Q).card : ℚ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr empty)
        have each : ∀ m ∈ pre G t Q, share G t m = 1 / ((pre G t Q).card : ℚ) := by
          intro m hm
          obtain ⟨h,he⟩ := mem_filter.mp hm
          unfold share
          rw [if_pos h,he]
        rw [sum_congr rfl each,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self nz]
      _ = _ := by simp
  have rows : ∀ P ∈ level G t, ∑ e ∈ G, wt G t P e = ((t-1-3:ℕ):ℚ) :=
    fun P pl => Frame.row (show Frame G t P from ⟨w,pl⟩)
  rw [sum_congr rfl rows,sum_const,nsmul_eq_mul,mul_comm,← Nat.cast_mul,← w.levels.2] at le
  exact (not_le.mpr (card_lt_card (erase_ssubset m))) (by exact_mod_cast le)

theorem meet (eg : e ∈ G) (fg : f ∈ G) (eb : Bridge G e) (fb : Bridge G f) :
    ∃ z ∈ e, z ∈ f := by
  by_contra no
  obtain ⟨M,m,em,fm⟩ := extend_two w.simple eg fg (disjoint_left.mpr fun {_} h j => no ⟨_,h,j⟩)
  have hm := mem_family.mpr m
  rw [w.levels.1,mem_union] at hm
  rcases hm with pl|ql
  · exact eb.excluded w.simple (full_of_level w.simple w.order pl) em
  obtain ⟨⟨P,g⟩,h,rfl⟩ := w.reached ql
  have hp := full_of_level w.simple w.order (mem_product.mp (mem_filter.mp h).1).1
  change e ∈ flipEdge P g at em
  change f ∈ flipEdge P g at fm
  have ee := (mem_flip.mp em).resolve_right (fun a => eb.excluded w.simple hp a.1)
  have fe := (mem_flip.mp fm).resolve_right (fun a => fb.excluded w.simple hp a.1)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < e.card by rw [w.simple e eg];decide)
  exact no ⟨z,hz,by rwa [fe,← ee]⟩

/-- All the even-cut bridges share one endpoint. -/
theorem hub : ∃ z ∈ verts G, ∀ e ∈ G, Bridge G e → z ∈ e := by
  by_cases has : ∃ e ∈ G, Bridge G e
  · obtain ⟨e,eg,eb⟩ := has
    have dup := eb
    obtain ⟨X,_,_,⟨x,hx,y,hy,rfl⟩,cut⟩ := dup
    by_cases all : ∀ f ∈ G, Bridge G f → x ∈ f
    · exact ⟨x,mem_verts.mpr ⟨_,eg,by simp⟩,all⟩
    push Not at all
    obtain ⟨f,fg,fb,xf⟩ := all
    have yf : y ∈ f := by
      obtain ⟨z,hz,m⟩ := w.meet eg fg eb fb
      simp at hz
      grind
    refine ⟨y,mem_verts.mpr ⟨_,eg,by simp⟩,?_⟩
    intro g gg gb
    by_contra yg
    have xg : x ∈ g := by
      obtain ⟨z,hz,m⟩ := w.meet eg gg eb gb
      simp at hz
      grind
    obtain ⟨z,zf,zg⟩ := w.meet fg gg fb gb
    have zx : z ≠ x := by grind
    have zy : z ≠ y := by grind
    by_cases h : z ∈ X
    · have eq : ({z,y} : Finset V) = f := eq_of_subset_of_card_le
        (insert_subset zf (singleton_subset_iff.mpr yf)) (by rw [w.simple f fg,card_pair zy])
      exact xf (by rw [← eq,cut z h y hy (eq.symm ▸ fg)];simp)
    · have eq : ({x,z} : Finset V) = g := eq_of_subset_of_card_le
        (insert_subset xg (singleton_subset_iff.mpr zg)) (by rw [w.simple g gg,card_pair zx.symm])
      exact yg (by rw [← eq,cut x hx z h (eq.symm ▸ gg)];simp)
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (verts G).card by rw [w.order];have := w.big;omega)
    exact ⟨_,hx,fun e eg eb => (has ⟨_,eg,eb⟩).elim⟩

end Win
end Extrema
