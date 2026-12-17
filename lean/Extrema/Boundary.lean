import Extrema.Inverse

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P Q S : Graph V}
  {e A B F : Finset V} {t : ℕ} {x y a b : V}

def link (G S : Graph V) (B : Finset V) :=
  G.filter fun e => ∃ x ∈ verts S, ∃ y ∈ B, e = {x,y}

theorem link_in (h : ({x,y} : Finset V) ∈ G) (hx : x ∈ verts S) (hy : y ∈ B) :
    ({x,y} : Finset V) ∈ link G S B := mem_filter.mpr ⟨h,_,hx,_,hy,rfl⟩

theorem flip_pair {x y : V} (h : ({x,y} : Finset V) ∈ G) :
    ({y,x} : Finset V) ∈ G := by rw [pair_comm]; exact h

def Narrow (G P S : Graph V) : Prop :=
  ∀ F ∈ P, F ∉ S → ∀ e ∈ link G S F, ∀ f ∈ link G S F, e = f

/-- All outside pairs linked both to the old region S and to B. -/
def fan (G P S : Graph V) (B : Finset V) :=
  (P \ S).filter fun F => F ≠ B ∧ (link G S F).Nonempty ∧ (link G {B} F).Nonempty

def tag (B e : Finset V) (p : Move V) := if p.2 = e then B else p.2

theorem swap_ne (ne : a ≠ b) (nb : a ≠ y) : ({a,x} : Finset V) ≠ {b,y} := by
  intro eq
  have ha : a ∈ ({b,y} : Finset V) := by rw [← eq];simp
  simp [ne,nb] at ha

structure Boundary (G P S : Graph V) (x a y b : V) : Prop where
  hs : Simple G
  full : Full G P
  sub : S ⊆ P
  left : ({x,a} : Finset V) ∈ S
  right : ({y,b} : Finset V) ∈ P
  out : ({y,b} : Finset V) ∉ S
  edge : ({x,y} : Finset V) ∈ G
  narrow : Narrow G P S

namespace Boundary
variable (c : Boundary G P S x a y b)
include c

theorem xS : x ∈ verts S := mem_verts.mpr ⟨_,c.left,by simp⟩
theorem aS : a ∈ verts S := mem_verts.mpr ⟨_,c.left,by simp⟩
theorem bS : b ∉ verts S := c.full.mat.outside c.sub c.right c.out (by simp)

theorem uniqueB {z w : V} (zS : z ∈ verts S) (wB : w ∈ ({y,b} : Finset V))
    (h : ({z,w} : Finset V) ∈ G) : z = x ∧ w = y := by
  have eq := c.narrow _ c.right c.out _ (link_in h zS wB) _
    (link_in c.edge c.xS (by simp))
  have yw : y ∉ verts S := c.full.mat.outside c.sub c.right c.out (by simp)
  have ws := c.full.mat.outside c.sub c.right c.out wB
  have hz : z ∈ ({x,y} : Finset V) := by rw [← eq]; simp
  have hw : w ∈ ({x,y} : Finset V) := by rw [← eq]; simp
  have xs := c.xS
  simp at hz hw
  grind

theorem miss : ({a,b} : Finset V) ∉ G := by
  intro h
  have eq := (c.uniqueB c.aS (by simp) h).1
  have card := c.hs _ (c.full.sub (c.sub c.left))
  simp [eq] at card

theorem facts :
    Maximal G (flipEdge P {x,y}) ∧ (flipEdge P {x,y}).card + 1 = P.card ∧
    a ∉ verts (flipEdge P {x,y}) ∧ b ∉ verts (flipEdge P {x,y}) :=
  flip_facts c.hs c.full (c.sub c.left) c.right
    (by intro eq;exact c.out (eq ▸ c.left)) c.edge c.miss

theorem locate {i j : V} (hf : ({i,j} : Finset V) ∈ flipEdge P {x,y})
    (ai : ({a,i} : Finset V) ∈ G) (bj : ({b,j} : Finset V) ∈ G) :
    (({i,j} : Finset V) = {x,y} ∧ i = x ∧ j = y) ∨
    (({i,j} : Finset V) ∈ fan G P S {y,b}) := by
  have yb : y ≠ b := by
    have := c.hs _ (c.full.sub c.right)
    by_contra eq
    simp [eq] at this
  rcases mem_flip.mp hf with eq | ⟨fp,d⟩
  · have hi : i ∈ ({x,y} : Finset V) := by rw [← eq];simp
    have hj : j ∈ ({x,y} : Finset V) := by rw [← eq];simp
    have jx : j ≠ x := by
      intro hx
      have := c.uniqueB (hx ▸ c.xS : j ∈ verts S) (by simp : b ∈ ({y,b} : Finset V)) (flip_pair bj)
      exact yb this.2.symm
    have ij : i ≠ j := by
      have hh := c.hs _ c.edge
      rw [← eq] at hh
      by_contra hij
      simp [hij] at hh
    simp at hi hj
    exact .inl ⟨eq,by grind,by grind⟩
  · have out : ({i,j} : Finset V) ∉ S := by
      intro mem
      have jS := mem_verts.mpr (show ∃ f ∈ S, j ∈ f from ⟨_,mem,by simp⟩)
      exact yb (c.uniqueB jS (by simp) (flip_pair bj)).2.symm
    have diff : ({i,j} : Finset V) ≠ {y,b} := by
      intro eq
      exact disjoint_left.mp d (show y ∈ ({i,j} : Finset V) by rw [eq];simp) (by simp)
    exact .inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨fp,out⟩,diff,
      ⟨_,link_in ai c.aS (by simp)⟩,⟨_,link_in bj (by simp [verts]) (by simp)⟩⟩)

theorem describe (hn : (verts G).card = 2*t) {p : Move V}
    (h : p ∈ pre G t (flipEdge P {x,y})) :
    ∃ i j, p = rebuild a b (flipEdge P {x,y}) i j ∧
      ({a,i} : Finset V) ∈ G ∧
      ((({i,j} : Finset V) = {x,y} ∧ i = x ∧ j = y) ∨
       ({i,j} : Finset V) ∈ fan G P S {y,b}) := by
  have ag := verts_mono c.full.sub (verts_mono c.sub c.aS)
  have bg : b ∈ verts G := mem_verts.mpr ⟨_,c.full.sub c.right,by simp⟩
  have ab : a ≠ b := fun he => c.bS (he ▸ c.aS)
  obtain ⟨i,j,eq,fq,ai,bj⟩ := reconstruct c.hs hn ag bg ab c.facts.2.2.1 c.facts.2.2.2 h
  exact ⟨i,j,eq,ai,c.locate fq ai bj⟩

theorem tag_fan {i j : V} (h : ({i,j} : Finset V) ∈ fan G P S {y,b}) :
    tag {y,b} {x,y} (rebuild a b (flipEdge P {x,y}) i j) = ({i,j} : Finset V) := by
  have no := (mem_sdiff.mp (mem_filter.mp h).1).2
  have inP := (mem_sdiff.mp (mem_filter.mp h).1).1
  have ne : ({i,j} : Finset V) ≠ {x,y} := by
    intro eq
    exact c.full.mat.outside c.sub inP no (show x ∈ ({i,j} : Finset V) by rw [eq];simp) c.xS
  simp [tag,rebuild,ne]

theorem multiplicity (hn : (verts G).card = 2*t) :
    (pre G t (flipEdge P {x,y})).card ≤ (fan G P S {y,b}).card + 1 := by
  have no : ({y,b} : Finset V) ∉ fan G P S {y,b} := by simp [fan]
  rw [← card_insert_of_notMem no]
  apply card_le_card_of_injOn (tag {y,b} {x,y})
  · intro p hp
    obtain ⟨i,j,rfl,_,hh⟩ := c.describe hn hp
    rcases hh with ⟨eq,_,_⟩ | h
    · simp [tag,rebuild,eq]
    · rw [c.tag_fan h]; exact mem_insert_of_mem h
  · intro p hp q hq eq
    obtain ⟨i,j,rfl,ai,h1⟩ := c.describe hn hp
    obtain ⟨l,m,rfl,al,h2⟩ := c.describe hn hq
    rcases h1 with ⟨_,rfl,rfl⟩ | h1 <;> rcases h2 with ⟨_,h2,h3⟩ | h2
    · subst l; subst m; rfl
    · rw [c.tag_fan h2] at eq
      simp [tag,rebuild] at eq
      exact ((mem_filter.mp h2).2.1 eq.symm).elim
    · rw [c.tag_fan h1] at eq
      subst l; subst m
      simp [tag,rebuild] at eq
      exact ((mem_filter.mp h1).2.1 eq).elim
    · rw [c.tag_fan h1,c.tag_fan h2] at eq
      obtain ⟨fp,fo⟩ := mem_sdiff.mp (mem_filter.mp h1).1
      have hit := c.narrow _ fp fo _ (link_in ai c.aS (by simp)) _
        (link_in al c.aS (by rw [eq];simp))
      have il : i = l := by
        have hi : i ∈ ({a,l} : Finset V) := by rw [← hit];simp
        have ia : i ≠ a := by
          intro H
          have := c.hs _ ai
          simp [H] at this
        simpa [ia] using hi
      subst l
      have jm : j = m := by
        have hj : j ∈ ({i,m} : Finset V) := by rw [← eq];simp
        have ji : j ≠ i := by
          intro H
          have := c.hs _ (c.full.sub fp)
          simp [H] at this
        simpa [ji] using hj
      subst m; rfl

end Boundary
end Extrema
