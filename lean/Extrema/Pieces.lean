import Extrema.Spare
import Extrema.Masks
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P S T : Graph V} {t : ℕ}
    {A B C e f : Finset V} {x y a b : V}
variable {X Y : Finset V} {w z u : V}

def ClosedUnder (P : Graph V) (X : Finset V) : Prop :=
  ∀ e ∈ P, ∀ i ∈ e, i ∈ X → e ⊆ X

theorem ClosedUnder.combine (a : ClosedUnder P X) (b : ClosedUnder P Y) :
    ClosedUnder P (X ∪ Y) := by
  intro e h i he hi
  rcases mem_union.mp hi with m|m
  · exact (a _ h _ he m).trans subset_union_left
  · exact (b _ h _ he m).trans subset_union_right

omit [DecidableEq V] in
theorem closed_pair (m : Matching P) (h : e ∈ P) : ClosedUnder P e := by
  intro f hf i hi he
  exact (m _ hf _ h i hi he).le

structure Piece (G P : Graph V) (t : ℕ) (X : Finset V) : Prop where
  sub : X ⊆ verts G
  first : ClosedUnder P X
  second : ClosedUnder (spare G P t) X

theorem Piece.combine (a : Piece G P t X) (b : Piece G P t Y) : Piece G P t (X ∪ Y) :=
  ⟨union_subset a.sub b.sub,a.first.combine b.first,a.second.combine b.second⟩

structure Tile (G P : Graph V) (t : ℕ) (x a b y : V) : Prop where
  left : ({x,a} : Finset V) ∈ P
  right : ({y,b} : Finset V) ∈ P
  top : ({x,y} : Finset V) ∈ spare G P t
  bottom : ({a,b} : Finset V) ∈ spare G P t

def box (x a b y : V) : Finset V := {x,a} ∪ ({y,b} : Finset V)

structure Rooted (G : Graph V) (t : ℕ) (P : Graph V) (w : V) : Prop extends Frame G t P where
  root : w ∈ verts G
  center : ∀ e ∈ G, Bridge G e → w ∈ e

namespace Frame
variable (q : Frame G t P)
include q

theorem spare_size : (verts (spare G P t)).card = 12 := by
  rw [q.spare_mat.coverSize q.simple (fun _ m => (in_spare.mp m).1),q.six_spare]

theorem tile (m : x ∈ verts (spare G P t)) : ∃ a b y, Tile G P t x a b y := by
  obtain ⟨e,he,xe⟩ := mem_verts.mp m
  obtain ⟨y,_,rfl⟩ := q.simple.pair (in_spare.mp he).1 xe
  obtain ⟨a,pa⟩ := q.mate (by simp : x ∈ ({x,y} : Finset V)) (in_spare.mp he).1
  obtain ⟨b,pb⟩ := q.mate (by simp : y ∈ ({x,y} : Finset V)) (in_spare.mp he).1
  exact ⟨a,b,y,pa,pb,he,q.other pa pb he⟩

theorem box_data (d : Tile G P t x a b y) :
    Piece G P t (box x a b y) ∧ (box x a b y).card = 4 ∧
    box x a b y ⊆ verts (spare G P t) := by
  have eq : box x a b y = {x,y} ∪ ({a,b} : Finset V) := by ext; simp [box];tauto
  have ne : ({x,a} : Finset V) ≠ {y,b} := fun h => q.far d.left d.top (by rw [h];simp)
  have dis : Disjoint ({x,a} : Finset V) ({y,b} : Finset V) :=
    disjoint_left.mpr fun {i} l r => ne (q.full.mat _ d.left _ d.right _ l r)
  have sub : box x a b y ⊆ verts (spare G P t) := by
    rw [eq]
    exact union_subset (Small.subverts d.top) (Small.subverts d.bottom)
  refine ⟨⟨sub.trans (verts_mono (fun _ h => (in_spare.mp h).1)),
    (closed_pair q.full.mat d.left).combine (closed_pair q.full.mat d.right),?_⟩,?_,sub⟩
  · rw [eq]
    exact (closed_pair q.spare_mat d.top).combine (closed_pair q.spare_mat d.bottom)
  · rw [box,card_union_of_disjoint dis,q.simple _ (q.full.sub d.left),
      q.simple _ (q.full.sub d.right)]

theorem line (xg : x ∈ verts G) (no : x ∉ verts (spare G P t)) :
    ∃ a, ({x,a} : Finset V) ∈ P ∧ Piece G P t {x,a} ∧
      Disjoint ({x,a} : Finset V) (verts (spare G P t)) := by
  obtain ⟨e,he,xe⟩ := mem_verts.mp (q.full.cover xg)
  obtain ⟨a,_,rfl⟩ := q.simple.pair (q.full.sub he) xe
  have dis : Disjoint ({x,a} : Finset V) (verts (spare G P t)) := by
    apply disjoint_left.mpr
    intro i hi m
    obtain ⟨r,s,z,d⟩ := q.tile m
    obtain ⟨p,_,sub⟩ := q.box_data d
    exact no (sub (p.first _ he i hi (by simp [box]) (by simp)))
  exact ⟨a,he,⟨Small.subverts (q.full.sub he),closed_pair q.full.mat he,
    fun _ m _ hi hx => (disjoint_left.mp dis hx (mem_verts.mpr ⟨_,m,hi⟩)).elim⟩,dis⟩

end Frame

theorem Tile.inside (d : Tile G P t x a b y) (p : Piece G P t X) (m : x ∈ X) :
    box x a b y ⊆ X := by
  have ym := p.second _ d.top x (by simp) m (show y ∈ ({x,y} : Finset V) by simp)
  exact union_subset (p.first _ d.left x (by simp) m) (p.first _ d.right y (by simp) ym)

theorem Tile.outside (d : Tile G P t x a b y) (p : Piece G P t X) (m : x ∉ X) :
    Disjoint (box x a b y) X := by
  apply disjoint_left.mpr
  intro i hi ix
  apply m
  rcases mem_union.mp hi with l|r
  · exact p.first _ d.left i l ix (by simp)
  · have ym := p.first _ d.right i r ix (show y ∈ ({y,b} : Finset V) by simp)
    exact p.second _ d.top y (by simp) ym (by simp)

theorem Rooted.access (q : Rooted G t P w) (p : Piece G P t X) (ne : X.Nonempty)
    (out : w ∉ X) : ∃ i ∈ X, ({w,i} : Finset V) ∈ G := by
  obtain ⟨e,h,⟨i,ie,ix⟩,j,je,jo⟩ := q.connected _ ne
    ⟨p.sub,fun h => out (h q.root)⟩
  have ep : e ∉ P := fun m => jo (p.first _ m _ ie ix je)
  have nz : wt G t P e ≠ 0 :=
    fun z => jo (p.second _ (in_spare.mpr ⟨h,ep,z⟩) _ ie ix je)
  have we := q.center _ h (q.single_edge h ep nz).1
  have wi : w ≠ i := by grind
  have eq : ({w,i} : Finset V) = e := eq_of_subset_of_card_le
    (insert_subset we (singleton_subset_iff.mpr ie)) (by rw [q.simple _ h,card_pair wi])
  exact ⟨_,ix,eq.symm ▸ h⟩

end Extrema
