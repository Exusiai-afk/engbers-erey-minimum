import Extrema.Arm

namespace Extrema
open Finset

/-- A spanning-tree certificate using smaller labels. -/
def Back (G : Graph ℕ) : Prop :=
  ∀ x ∈ verts G, x ≠ 0 → ∃ y ∈ verts G, y < x ∧ ({x,y} : Finset ℕ) ∈ G

theorem Back.connected {G : Graph ℕ} (h : Back G) : Connected G := by
  have cross : ∀ S : Finset ℕ, S ⊆ verts G → S.Nonempty → 0 ∉ S →
      ∃ x ∈ S, ∃ y ∈ verts G, y ∉ S ∧ ({x,y} : Finset ℕ) ∈ G := by
    intro S sub ne no
    have mem := min'_mem S ne
    obtain ⟨y,ym,lt,xy⟩ := h _ (sub mem) (by intro eq;exact no (eq ▸ mem))
    exact ⟨_,mem,y,ym,fun hy => (not_lt.mpr (min'_le _ _ hy)) lt,xy⟩
  intro S ne lt
  by_cases z : 0 ∈ S
  · have dif : (verts G \ S).Nonempty := by
      obtain ⟨x,hx,no⟩ := (ssubset_iff_of_subset lt.1).mp lt
      exact ⟨x,mem_sdiff.mpr ⟨hx,no⟩⟩
    obtain ⟨x,hx,y,ym,no,xy⟩ := cross _ sdiff_subset dif (by simp [z])
    have ys : y ∈ S := by simpa [ym] using no
    exact ⟨_,xy,⟨y,by simp,ys⟩,x,by simp,(mem_sdiff.mp hx).2⟩
  · obtain ⟨x,hx,y,_,no,xy⟩ := cross _ lt.1 ne z
    exact ⟨_,xy,⟨x,by simp,hx⟩,y,by simp,no⟩

structure Base (G : Graph ℕ) (n : ℕ) : Prop where
  simple : Simple G
  vs : verts G = range n
  edges : G.card = n+2
  back : Back G

def more (G : Graph ℕ) (n : ℕ) := arm G 0 n (n+1)

variable {G : Graph ℕ} {n : ℕ}

theorem Base.fresh (b : Base G n) : n ∉ verts G ∧ n+1 ∉ verts G := by simp [b.vs]

theorem Base.more (b : Base G n) (pos : 0 < n) : Base (Extrema.more G n) (n+2) := by
  have ng := b.fresh.1
  have nz : n ≠ 0 := by omega
  have vs : verts (Extrema.more G n) = range (n+2) := by
    ext x
    have base := b.vs
    unfold verts at base
    simp only [Extrema.more,arm,verts,biUnion_insert,id_eq,base,mem_union,mem_range,mem_insert,mem_singleton]
    omega
  refine ⟨?_,vs,?_,?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | h
    · exact card_pair nz
    rcases mem_insert.mp h with rfl | m
    · exact card_pair (by omega)
    exact b.simple _ m
  · have ne : ({n,0} : Finset ℕ) ≠ {n,n+1} := by
      intro eq
      have hh : 0 ∈ ({n,n+1} : Finset ℕ) := by rw [← eq];simp
      simp [Ne.symm nz] at hh
    unfold Extrema.more arm
    rw [card_insert_of_notMem (by simp [ne,fresh_pair ng]),card_insert_of_notMem (fresh_pair ng _),b.edges]
  · intro x hx xn
    rw [vs,mem_range] at hx
    by_cases h : x < n
    · obtain ⟨y,ym,lt,xy⟩ := b.back x (by simpa [b.vs]) xn
      exact ⟨y,by rw [vs,mem_range];omega,lt,mem_insert_of_mem (mem_insert_of_mem xy)⟩
    rcases (by omega : x = n ∨ x = n+1) with rfl|rfl
    · exact ⟨0,by rw [vs,mem_range];omega,pos,mem_insert_self _ _⟩
    · exact ⟨n,by rw [vs,mem_range];omega,by omega,by
        rw [pair_comm]; exact mem_insert_of_mem (mem_insert_self _ _)⟩

structure Data (G : Graph ℕ) (n c s d r : ℕ) : Prop extends Base G n where
  num : (family G).card = c
  size : total G = s
  restNum : (family (cut G {0})).card = d
  restSize : total (cut G {0}) = r

variable {c s d r : ℕ}

theorem Data.step (h : Data G n c s d r) (pos : 0 < n) :
    Data (more G n) (n+2) (c+d) (s+c+(r+d)) d (r+d) := by
  obtain ⟨ng,ng'⟩ := h.toBase.fresh
  have st := arm_stats (w := 0) ng ng' (by omega) (by omega)
  rw [h.num,h.size,h.restNum,h.restSize] at st
  exact ⟨h.toBase.more pos,st.1,st.2.1,st.2.2.1,st.2.2.2⟩

end Extrema
