import Extrema.Growth

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S : Graph V}
  {e B : Finset V} {t : ℕ}

theorem frontier_nonempty (hs : Simple G) (hc : Connected G) (hp : Full G P)
    (sub : S ⊆ P) (ne : S.Nonempty) (lt : S ≠ P) : (frontier G P S).Nonempty := by
  obtain ⟨A,hA⟩ := ne
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < A.card by rw [hs _ (hp.sub (sub hA))];decide)
  have vs : verts S ⊂ verts G := by
    refine ⟨verts_mono (sub.trans hp.sub),?_⟩
    intro inc
    apply lt
    apply Subset.antisymm sub
    intro B hB
    by_contra out
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by rw [hs _ (hp.sub hB)];decide)
    exact hp.mat.outside sub hB out hy (inc (mem_verts.mpr ⟨_,hp.sub hB,hy⟩))
  obtain ⟨f,hf,⟨x,xe,xs⟩,y,ye,yo⟩ := hc _ ⟨_,mem_verts.mpr ⟨_,hA,hz⟩⟩ vs
  obtain ⟨B,hB,yb⟩ := mem_verts.mp (hp.cover (mem_verts.mpr ⟨_,hf,ye⟩))
  have no : B ∉ S := fun h => yo (mem_verts.mpr ⟨_,h,yb⟩)
  have xy : x ≠ y := by rintro rfl; contradiction
  have eq : ({x,y} : Finset V) = f :=
    eq_of_subset_of_card_le (insert_subset xe (singleton_subset_iff.mpr ye))
      (by rw [card_pair xy,hs _ hf])
  exact ⟨_,mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hB,no⟩,link_in (eq.symm ▸ hf) xs yb⟩⟩

def Good (G : Graph V) (t : ℕ) (P S : Graph V) : Prop :=
  2 * (S.card : ℚ) ≤ score G t P S + 2

def Rich (G : Graph V) (t : ℕ) (P : Graph V) (δ : ℚ) (S : Graph V) : Prop :=
  2 * (S.card : ℚ) ≤ score G t P S + δ

theorem Boundary.pay {x a y b : V} (c : Boundary G P S x a y b)
    (hn : (verts G).card = 2*t) (pl : P ∈ level G t)
    : 1 ≤ (((fan G P S {y,b}).card : ℚ)+1)*wt G t P {x,y} := by
  let B : Finset V := {y,b}
  let D := fan G P S B
  let w := wt G t P {x,y}
  have no : ({x,y} : Finset V) ∉ P :=
    fun h => c.bS (by
      have hh := c.full.mat _ h _ c.right y (by simp) (by simp)
      have := c.full.mat.outside c.sub c.right c.out (show x ∈ B by unfold B; rw [← hh];simp)
      exact (this c.xS).elim)
  have mt : (P,({x,y} : Finset V)) ∈ moves G t := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨pl,c.edge⟩,no,mem_level.mpr ⟨c.facts.1,?_⟩⟩
    change (flipEdge P {x,y}).card = t-1
    have := c.facts.2.1
    have := (mem_level.mp pl).2
    omega
  let r := (pre G t (flipEdge P {x,y})).card
  have hr : 0 < r := card_pos.mpr ⟨_,mem_filter.mpr ⟨mt,rfl⟩⟩
  have bound : (r : ℚ) ≤ D.card + 1 := by exact_mod_cast c.multiplicity hn
  have we : w = 1/(r : ℚ) := if_pos mt
  change 1 ≤ ((D.card : ℚ)+1)*w
  rw [we,← mul_div_assoc,mul_one]
  exact (le_div_iff₀ (by exact_mod_cast hr : (0 : ℚ) < r)).mpr (by simpa using bound)

theorem Boundary.grow {x a y b : V} (c : Boundary G P S x a y b)
    (hn : (verts G).card = 2*t) (pl : P ∈ level G t)
    (small : ∀ f ∈ frontier G P S, wt G t P {x,y} ≤ wt G t P f)
    {δ : ℚ} (good : Rich G t P δ S) :
    ∃ T ⊆ P, S.card < T.card ∧ Rich G t P δ T := by
  let B : Finset V := {y,b}
  let D := fan G P S B
  let w := wt G t P {x,y}
  have pay : 1 ≤ ((D.card : ℚ)+1)*w := c.pay hn pl
  have ds : D ⊆ P := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have dis : Disjoint D (insert B S) := by
    apply disjoint_left.mpr
    intro f hf hm
    obtain ⟨h,ne,_⟩ := mem_filter.mp hf
    exact (mem_sdiff.mp h).2 ((mem_insert.mp hm).resolve_left ne)
  have card : (D ∪ insert B S).card = D.card + (S.card + 1) := by
    rw [card_union_of_disjoint dis,card_insert_of_notMem c.out]
  refine ⟨_,union_subset ds (insert_subset c.right c.sub),by rw [card]; omega,?_⟩
  have first := gain_one (t := t) c.full c.sub c.right c.out
    (link_in c.edge c.xS (by simp))
  have rest := fan_gain c.full c.sub c.right c.out small (Subset.refl D)
  unfold Rich at *
  rw [card]
  push_cast
  change score G t P S + (1 + w) ≤ score G t P (insert B S) at first
  change score G t P (insert B S) + D.card * (2+w) ≤ score G t P (D ∪ insert B S) at rest
  linarith

theorem propagate (hs : Simple G) (hc : Connected G) (hn : (verts G).card = 2*t)
    (pl : P ∈ level G t) {δ : ℚ} {R : Graph V} (rs : R ⊆ P) (rn : R.Nonempty)
    (start : Rich G t P δ R) : Rich G t P δ P := by
  classical
  have hp := full_of_level hs hn pl
  let regions := P.powerset.filter (Rich G t P δ)
  have base : R ∈ regions := mem_filter.mpr ⟨mem_powerset.mpr rs,start⟩
  obtain ⟨S,hS,best⟩ := exists_max_image regions Finset.card ⟨_,base⟩
  obtain ⟨sp,good⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp sp
  have ne := card_pos.mp (lt_of_lt_of_le (card_pos.mpr rn) (best _ base))
  by_cases eq : S = P
  · exact eq ▸ good
  have narrow : Narrow G P S := by
    intro B hb out e he f hf
    by_contra diff
    have step := gain_two (t := t) hp sub hb out he hf diff
    have larger : insert B S ∈ regions := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb sub),?_⟩
      unfold Rich at *
      rw [card_insert_of_notMem out, Nat.cast_add,Nat.cast_one]
      linarith [show 0 ≤ wt G t P e from wt_nonneg]
    have := best _ larger
    rw [card_insert_of_notMem out] at this
    omega
  obtain ⟨e,he,small⟩ := exists_min_image (frontier G P S) (wt G t P)
    (frontier_nonempty hs hc hp sub ne eq)
  obtain ⟨B,bo,hb⟩ := mem_biUnion.mp he
  obtain ⟨bp,out⟩ := mem_sdiff.mp bo
  obtain ⟨eg,x,xs,y,yb,rfl⟩ := mem_filter.mp hb
  obtain ⟨C,cS,xc⟩ := mem_verts.mp xs
  obtain ⟨a,_,rfl⟩ := hs.pair (hp.sub (sub cS)) xc
  obtain ⟨b,_,rfl⟩ := hs.pair (hp.sub bp) yb
  have cut : Boundary G P S x a y b := ⟨hs,hp,sub,cS,bp,out,eg,narrow⟩
  obtain ⟨T,ts,lt,tg⟩ := cut.grow hn pl small good
  exact (not_lt.mpr (best T (mem_filter.mpr ⟨mem_powerset.mpr ts,tg⟩)) lt).elim

/-- The weighted sum is proved by growing a region of contracted vertices,
without constructing a quotient multigraph or choosing a spanning tree. -/
theorem whole_good (hs : Simple G) (hc : Connected G) (hn : (verts G).card = 2*t)
    (ht : 0 < t) (pl : P ∈ level G t) : Good G t P P := by
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < P.card by rw [(mem_level.mp pl).2];assumption)
  apply propagate hs hc hn pl (δ := 2) (singleton_subset_iff.mpr hA) (singleton_nonempty _)
  have nonneg : 0 ≤ score G t P {A} :=
    sum_nonneg fun _ _ => add_nonneg (by decide) wt_nonneg
  unfold Rich
  rw [card_singleton,Nat.cast_one]
  linarith

end Extrema
