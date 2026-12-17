import Extrema.Switch

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P Q : Graph V} {t : ℕ} {a b : V}

abbrev Move (V : Type) := Graph V × Finset V
def result (m : Move V) := flipEdge m.1 m.2
def moves (G : Graph V) (t : ℕ) :=
  ((level G t) ×ˢ G).filter fun m => m.2 ∉ m.1 ∧ result m ∈ level G (t-1)
def pre (G : Graph V) (t : ℕ) (Q : Graph V) :=
  (moves G t).filter fun m => result m = Q

theorem mem_pre {p : Move V} : p ∈ pre G t Q ↔
    p.1 ∈ level G t ∧ p.2 ∈ G ∧ p.2 ∉ p.1 ∧ Q ∈ level G (t-1) ∧ result p = Q := by
  simp only [pre,moves,mem_filter,mem_product]
  grind

/-- Everything retained in Q, except the inserted edge, is still present in P.
Each uncovered vertex was originally matched into the inserted edge. -/
theorem recover_endpoint (hs : Simple G) (hp : Full G P) {f : Finset V}
    (hag : a ∈ verts G) (ha : a ∉ verts (flipEdge P f)) :
    ∃ i ∈ f, ({a,i} : Finset V) ∈ P := by
  obtain ⟨e,he,ae⟩ := mem_verts.mp (hp.cover hag)
  obtain ⟨i,ne,rfl⟩ := hs.pair (hp.sub he) ae
  refine ⟨i,?_,he⟩
  by_contra no
  have af : a ∉ f := fun h => ha (mem_verts.mpr ⟨_,mem_flip.mpr (.inl rfl),h⟩)
  have d : Disjoint ({a,i} : Finset V) f := by simp [af,no]
  exact ha (mem_verts.mpr ⟨_,mem_flip.mpr (.inr ⟨he,d⟩),by simp⟩)

def rebuild (a b : V) (Q : Graph V) (i j : V) : Move V :=
  (insert {a,i} (insert {b,j} (Q.erase {i,j})), {i,j})

theorem reconstruct (hs : Simple G) (hn : (verts G).card = 2*t)
    (hag : a ∈ verts G) (hbg : b ∈ verts G) (ne : a ≠ b)
    (ha : a ∉ verts Q) (hb : b ∉ verts Q) {p : Move V} (h : p ∈ pre G t Q) :
    ∃ i j, p = rebuild a b Q i j ∧ ({i,j} : Finset V) ∈ Q ∧
      ({a,i} : Finset V) ∈ G ∧ ({b,j} : Finset V) ∈ G := by
  rcases p with ⟨P,f⟩
  obtain ⟨hp,hf,no,hq,eq⟩ := mem_pre.mp h
  change flipEdge P f = Q at eq
  have full := full_of_level hs hn hp
  have fq : f ∈ Q := eq ▸ (show f ∈ flipEdge P f from mem_flip.mpr (.inl rfl))
  obtain ⟨i,hi,ai⟩ := recover_endpoint hs full hag (show a ∉ verts (flipEdge P f) by rwa [eq])
  obtain ⟨j,hj,bj⟩ := recover_endpoint hs full hbg (show b ∉ verts (flipEdge P f) by rwa [eq])
  have af : a ∉ f := fun h => ha (mem_verts.mpr ⟨f,fq,h⟩)
  have anb : ({a,i} : Finset V) ≠ {b,j} := by
    intro ee
    have H : a ∈ ({b,j} : Finset V) := by rw [← ee];simp
    simp [ne] at H
    exact af (H.symm ▸ hj)
  have ij : i ≠ j := by
    intro e
    subst j
    exact anb (full.mat _ ai _ bj i (by simp) (by simp))
  have fe : f = ({i,j} : Finset V) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
      (by rw [hs f hf, card_pair ij])
  subst f
  refine ⟨i,j,?_,fq,full.sub ai,full.sub bj⟩
  have sub : Q.erase {i,j} ⊆ P := by
    intro e he
    obtain ⟨neq,inQ⟩ := mem_erase.mp he
    rw [← eq,mem_flip] at inQ
    exact (inQ.resolve_left neq).1
  have aiQ : ({a,i} : Finset V) ∉ Q := fun H => ha (mem_verts.mpr ⟨_,H,by simp⟩)
  have bjQ : ({b,j} : Finset V) ∉ Q := fun H => hb (mem_verts.mpr ⟨_,H,by simp⟩)
  refine Prod.ext ?_ rfl
  change P = insert {a,i} (insert {b,j} (Q.erase {i,j}))
  symm
  apply eq_of_subset_of_card_le (insert_subset ai (insert_subset bj sub))
  change P.card ≤ (insert {a,i} (insert {b,j} (Q.erase {i,j})) : Graph V).card
  change P ∈ level G t at hp
  rw [card_insert_of_notMem (by simp [anb,aiQ]), card_insert_of_notMem (by simp [bjQ]),
      card_erase_of_mem fq, (mem_level.mp hp).2, (mem_level.mp hq).2]
  omega

end Extrema
