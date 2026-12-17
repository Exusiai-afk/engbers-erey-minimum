import Extrema.Layout
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S T : Graph V} {t : ℕ}
    {A B C e f : Finset V} {x y a b : V}
variable {X Y : Finset V} {w z u : V}
variable {H : Graph ℕ} {n k : ℕ}

namespace Rooted
variable (q : Rooted G t P w)
include q

theorem next_pair (l : Layout G P t w H n 12) (pos : 0 < n) (lt : n < 2*t) :
    Layout G P t w (more H n) (n+2) 12 := by
  obtain ⟨X,p,c,used,f,fw,img,inc⟩ := l
  have wx : w ∈ X := img ▸ (fw ▸ mem_image_of_mem f (mem_range.mpr pos) : w ∈ (range n).image f)
  have sub : verts (spare G P t) ⊆ X := by
    have eq := eq_of_subset_of_card_le inter_subset_right
      (show (verts (spare G P t)).card ≤ (X ∩ verts (spare G P t)).card by rw [used,q.spare_size])
    exact inter_eq_right.mp eq
  have no : ¬ verts G ⊆ X := by
    intro h
    have := card_le_card h
    rw [q.order,c] at this
    omega
  obtain ⟨i,ig,ix⟩ := not_subset.mp no
  obtain ⟨a,ma,pa,_⟩ := q.line ig (fun m => ix (sub m))
  have dis : Disjoint ({i,a} : Finset V) X := by
    apply disjoint_left.mpr
    intro j jm jx
    exact ix (p.first _ ma j jm jx (by simp))
  obtain ⟨x,xe,bridge⟩ := q.access pa ⟨i,by simp⟩ (fun h => disjoint_left.mp dis h wx)
  obtain ⟨y,_,eq⟩ := q.simple.pair (q.full.sub ma) xe
  rw [eq] at dis ma pa
  let g := put f n x y
  have same : ∀ j < n, g j = f j := fun _ h => put_old h
  have gw : g 0 = w := (same _ pos).trans fw
  refine ⟨_,p.combine pa,by rw [card_union_of_disjoint dis.symm,c,q.simple _ (q.full.sub ma)],
    ?_,g,gw,by rw [put_image,img],?_⟩
  · rw [inter_eq_right.mpr (sub.trans subset_union_left),q.spare_size]
  · have u0 : g n = x := by simp [g,put]
    have u1 : g (n+1) = y := by simp [g,put]
    intro e he
    simp only [more,arm,mem_insert] at he
    rcases he with rfl|rfl|old
    · exact ⟨by simp [insert_subset_iff],by
        rw [image_insert,image_singleton,u0,gw];exact flip_pair bridge⟩
    · exact ⟨by simp [insert_subset_iff],by
        rw [image_insert,image_singleton,u0,u1];exact q.full.sub ma⟩
    · exact keep_edges (by omega) same inc _ old

theorem finish (h : Base H n) (l : Layout G P t w H n 12) (pos : 0 < n)
    (r : ℕ) (size : n+2*r = 2*t) : CopyOf G (withArms H n r) := by
  have aux (j : ℕ) (le : j ≤ r) :
      Base (withArms H n j) (n+2*j) ∧ Layout G P t w (withArms H n j) (n+2*j) 12 := by
    induction j with
    | zero => exact ⟨h,l⟩
    | succ j ih =>
      obtain ⟨base,lay⟩ := ih (by omega)
      rw [withArms,show n+2*(j+1) = n+2*j+2 by omega]
      exact ⟨base.more (by omega),q.next_pair lay (by omega) (by omega)⟩
  obtain ⟨base,lay⟩ := aux r le_rfl
  exact lay.complete base (by rw [q.edges,size])

theorem classify :
    CopyOf G (withArms twelve.toFinset 12 (t-6)) ∨
    (7 ≤ t ∧ CopyOf G (withArms fourteen.toFinset 14 (t-7))) := by
  have big := q.big
  by_cases m : w ∈ verts (spare G P t)
  · have a := q.attach (q.init_four m) (by decide) (by decide)
    have b := q.attach a (by decide) (by decide)
    have eq : addFour (addFour startFour 4) 8 = twelve.toFinset := by decide +kernel
    rw [eq] at b
    exact .inl (q.finish twelve_base b (by decide) (t-6) (by omega))
  · have a := q.attach (q.init_two m) (by decide) (by decide)
    have b := q.attach a (by decide) (by decide)
    have c := q.attach b (by decide) (by decide)
    have eq : addFour (addFour (addFour startTwo 2) 6) 10 = fourteen.toFinset :=
      by decide +kernel
    rw [eq] at c
    have lt : 7 ≤ t := by
      obtain ⟨X,p,hx,_⟩ := c
      have le := card_le_card p.sub
      rw [q.order,hx] at le
      omega
    exact .inr ⟨lt,q.finish fourteen_base c (by decide) (t-7) (by omega)⟩

end Rooted

/-- The two models in §4. The number of additional two-edge arms is determined
by the order. The second model has a separate matched pair at the centre. -/
def LargeShape (G : Graph V) (t : ℕ) : Prop :=
  CopyOf G (withArms twelve.toFinset 12 (t-6)) ∨
  (7 ≤ t ∧ CopyOf G (withArms fourteen.toFinset 14 (t-7)))

theorem large_iff (h : Tri G (2*t)) (big : 6 ≤ t) :
    mean G = (t:ℚ) - 1 + 1/((t:ℚ)-3) ↔ LargeShape G t := by
  constructor
  · intro eq
    have w : Win G t := by
      refine ⟨h,big,(even_recognition h.simple h.connected h.order
        (by rw [h.edges]) (by omega : 3 < t)).mp ?_⟩
      rw [Nat.cast_sub (show 3 ≤ t by omega)]
      exact_mod_cast eq
    obtain ⟨P,q⟩ := w.frame
    obtain ⟨u,ug,c⟩ := w.hub
    exact (show Rooted G t P u from ⟨q,ug,c⟩).classify
  · rintro (a | ⟨gt,b⟩)
    · rw [a.mean_eq,(square_hub (t-6)).2,show 6+(t-6) = t by omega]
    · rw [b.mean_eq,(edge_hub (t-7)).2,show 7+(t-7) = t by omega]

end Extrema
