import Extrema.Square
import Extrema.Hub
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S T : Graph V} {t : ℕ}
    {A B C e f : Finset V} {x y a b : V}

/-- The zero-weight cross edges of a fixed perfect matching. -/
def spare (G P : Graph V) (t : ℕ) :=
  (G \ P).filter fun e => wt G t P e = 0

@[simp] theorem in_spare : e ∈ spare G P t ↔ e ∈ G ∧ e ∉ P ∧ wt G t P e = 0 := by
  simp [spare,and_assoc]

theorem wt_le_one : wt G t P e ≤ 1 := by
  unfold wt share
  split
  next mt =>
    have h : 1 ≤ (pre G t (result (P,e))).card := card_pos.mpr
      ⟨_,mem_filter.mpr ⟨mt,rfl⟩⟩
    have c : (1:ℚ) ≤ (pre G t (result (P,e))).card := by exact_mod_cast h
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one c)).mpr (by simpa using c)
  · norm_num

namespace Frame
variable (q : Frame G t P)
include q

theorem single_edge (eg : e ∈ G) (ep : e ∉ P) (nz : wt G t P e ≠ 0) :
    Bridge G e ∧ wt G t P e = 1 := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (q.simple _ eg)
  obtain ⟨A,ap,xa⟩ := mem_verts.mp (q.full.cover (mem_verts.mpr
    ⟨_,eg,show x ∈ ({x,y} : Finset V) by simp⟩))
  obtain ⟨B,bp,yb⟩ := mem_verts.mp (q.full.cover (mem_verts.mpr
    ⟨_,eg,show y ∈ ({x,y} : Finset V) by simp⟩))
  have ne : A ≠ B := by
    rintro rfl
    have eq : ({x,y} : Finset V) = A := eq_of_subset_of_card_le
      (insert_subset xa (singleton_subset_iff.mpr yb)) (by rw [q.simple _ eg,q.simple _ (q.full.sub ap)])
    exact ep (eq.symm ▸ ap)
  have cut := q.separate ap bp ne (link_in eg (by simpa [verts] using xa) yb) nz
  exact ⟨cut.1,le_antisymm wt_le_one cut.2⟩

theorem six_spare : (spare G P t).card = 6 := by
  have eq : ∑ e ∈ G, wt G t P e = ∑ e ∈ (G \ P) \ spare G P t, wt G t P e := by
    symm
    apply sum_subset (sdiff_subset.trans sdiff_subset)
    intro e eg no
    by_cases ep : e ∈ P
    · exact if_neg fun mt => (mem_filter.mp mt).2.1 ep
    by_contra nz
    exact no (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨eg,ep⟩,fun h => nz (in_spare.mp h).2.2⟩)
  have each : ∀ e ∈ (G \ P) \ spare G P t, wt G t P e = 1 := by
    intro e m
    obtain ⟨h,no⟩ := mem_sdiff.mp m
    obtain ⟨eg,ep⟩ := mem_sdiff.mp h
    exact (q.single_edge eg ep (fun z => no (in_spare.mpr ⟨eg,ep,z⟩))).2
  rw [q.row,sum_congr rfl each,sum_const,nsmul_eq_mul,mul_one] at eq
  have n : t-1-3 = ((G \ P) \ spare G P t).card := by exact_mod_cast eq
  rw [card_sdiff_of_subset (show spare G P t ⊆ G \ P from filter_subset _ _),
    card_sdiff_of_subset q.full.sub,q.pc,q.edges] at n
  have := q.big
  omega

theorem mate (xe : x ∈ e) (eg : e ∈ G) : ∃ a, ({x,a} : Finset V) ∈ P := by
  obtain ⟨A,ap,xa⟩ := mem_verts.mp (q.full.cover (mem_verts.mpr ⟨_,eg,xe⟩))
  obtain ⟨a,_,rfl⟩ := q.simple.pair (q.full.sub ap) xa
  exact ⟨a,ap⟩

theorem far (pa : ({x,a} : Finset V) ∈ P) (d : ({x,y} : Finset V) ∈ spare G P t) :
    y ∉ ({x,a} : Finset V) := by
  intro h
  obtain ⟨eg,no,_⟩ := in_spare.mp d
  have eq : ({x,y} : Finset V) = {x,a} := eq_of_subset_of_card_le
    (insert_subset (by simp) (singleton_subset_iff.mpr h))
    (by rw [q.simple _ eg,q.simple _ (q.full.sub pa)])
  exact no (eq.symm ▸ pa)

theorem other (pa : ({x,a} : Finset V) ∈ P) (pb : ({y,b} : Finset V) ∈ P)
    (d : ({x,y} : Finset V) ∈ spare G P t) : ({a,b} : Finset V) ∈ spare G P t := by
  have ne : ({x,a} : Finset V) ≠ {y,b} := fun eq => q.far pa d (by rw [eq];simp)
  obtain ⟨eg,_,z⟩ := in_spare.mp d
  have fg := q.opposite pa pb ne eg z
  have no : ({a,b} : Finset V) ∉ P := fun ep => ne
    ((q.full.mat _ pa _ ep a (by simp) (by simp)).trans
      (q.full.mat _ ep _ pb b (by simp) (by simp)))
  refine in_spare.mpr ⟨fg,no,?_⟩
  have diff : ({a,b} : Finset V) ≠ {x,y} :=
    swap_ne (q.endpoints pa).symm (apart q.full.mat pa pb ne (by simp) (by simp))
  exact q.parallel (singleton_subset_iff.mpr pa) (one_good _ _ _ _) pb (by simp [ne.symm])
    (link_in fg (by simp [verts]) (by simp)) (link_in eg (by simp [verts]) (by simp)) diff

theorem unique_end {u : V} (d : ({x,y} : Finset V) ∈ spare G P t)
    (h : ({x,u} : Finset V) ∈ spare G P t) : y = u := by
  have eg := (in_spare.mp d).1
  have fg := (in_spare.mp h).1
  obtain ⟨a,pa⟩ := q.mate (by simp : x ∈ ({x,y} : Finset V)) eg
  obtain ⟨b,pb⟩ := q.mate (by simp : y ∈ ({x,y} : Finset V)) eg
  obtain ⟨v,pv⟩ := q.mate (by simp : u ∈ ({x,u} : Finset V)) fg
  have ab : ({x,a} : Finset V) ≠ {y,b} := fun eq => q.far pa d (by rw [eq]; simp)
  have ac : ({x,a} : Finset V) ≠ {u,v} := fun eq => q.far pa h (by rw [eq]; simp)
  have ag := (in_spare.mp (q.other pa pb d)).1
  have eq := q.only_partner pa pb pv ab ac eg ag fg (in_spare.mp (q.other pa pv h)).1
  have ub : u ∈ ({y,b} : Finset V) := by rw [← eq];simp
  by_contra yu
  have xb : x ≠ b := apart q.full.mat pa pb ab (by simp) (by simp)
  have xy : x ≠ y := apart q.full.mat pa pb ab (by simp) (by simp)
  have ea : ({x,y} : Finset V) ≠ {a,b} := swap_ne (q.endpoints pa) xb
  have fa : ({x,u} : Finset V) ≠ {a,b} := swap_ne (q.endpoints pa) xb
  have ef : ({x,y} : Finset V) ≠ {x,u} := by
    intro ee
    have yy : y ∈ ({x,u} : Finset V) := by rw [← ee];simp
    simp [xy.symm,yu] at yy
  have sp := singleton_subset_iff.mpr pa
  have bo : ({y,b} : Finset V) ∉ ({{x,a}} : Graph V) := by simp [ab.symm]
  have step := gain (t:=t) q.full sp pb bo
    (insert_subset (link_in eg (by simp [verts]) (by simp))
      (insert_subset (link_in fg (by simp [verts]) ub)
        (singleton_subset_iff.mpr (link_in ag (by simp [verts]) (by simp)))))
  rw [sum_insert (by simp [ef,ea] : ({x,y} : Finset V) ∉ ({{x,u},{a,b}} : Graph V)),
    sum_insert (by simp [fa] : ({x,u} : Finset V) ∉ ({{a,b}} : Graph V)),sum_singleton] at step
  have hi := q.cap (insert_subset pb sp) (insert_nonempty _ _)
  rw [card_pair ab.symm] at hi
  norm_num at hi
  have nz : 0 ≤ score G t P {{x,a}} := sum_nonneg fun _ _ => add_nonneg (by decide) wt_nonneg
  linarith [(in_spare.mp h).2.2,(in_spare.mp d).2.2,(in_spare.mp (q.other pa pb d)).2.2]

theorem spare_mat : Matching (spare G P t) := by
  intro e he f hf z ze zf
  obtain ⟨y,_,rfl⟩ := q.simple.pair (in_spare.mp he).1 ze
  obtain ⟨u,_,rfl⟩ := q.simple.pair (in_spare.mp hf).1 zf
  rw [q.unique_end he hf]

end Frame
end Extrema
