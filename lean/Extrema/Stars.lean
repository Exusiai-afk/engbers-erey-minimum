import Extrema.Basic

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V]

/-- uv together with edges ua for a ∈ A, vb for b ∈ B. -/
def stars (u v : V) (A B : Finset V) : Graph V :=
  insert {u,v} ((A.image fun a => ({u,a} : Finset V)) ∪
               (B.image fun b => ({v,b} : Finset V)))

structure Clean (u v : V) (A B : Finset V) : Prop where
  ne : u ≠ v
  ua : u ∉ A
  ub : u ∉ B
  va : v ∉ A
  vb : v ∉ B

variable {u v : V} {A B : Finset V} {G : Graph V}

@[simp] theorem mem_stars {e : Finset V} :
    e ∈ stars u v A B ↔ e = {u,v} ∨ (∃ x ∈ A, e = {u,x}) ∨ ∃ y ∈ B, e = {v,y} := by
  simp [stars, eq_comm]

theorem verts_stars (u v : V) (A B : Finset V) :
    verts (stars u v A B) = insert u (insert v (A ∪ B)) := by
  ext x
  simp only [verts, mem_biUnion, id_eq, mem_stars, mem_insert, mem_union]
  constructor
  · rintro ⟨e, he, hx⟩
    rcases he with rfl | ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩ <;> simp at hx <;> grind
  · rintro (rfl | rfl | h | h)
    · exact ⟨_, .inl rfl, by simp⟩
    · exact ⟨_, .inl rfl, by simp⟩
    · exact ⟨_, .inr (.inl ⟨x,h,rfl⟩), by simp⟩
    · exact ⟨_, .inr (.inr ⟨x,h,rfl⟩), by simp⟩

theorem Clean.vertices (h : Clean u v A B) :
    (verts (stars u v A B)).card = (A ∪ B).card + 2 := by
  rw [verts_stars, card_insert_of_notMem (by simp [h.ne,h.ua,h.ub]),
    card_insert_of_notMem (by simp [h.va,h.vb])]

theorem Clean.simple (h : Clean u v A B) : Simple (stars u v A B) := by
  intro e he
  rcases mem_stars.mp he with rfl | ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
  · exact card_pair h.ne
  · exact card_pair (by rintro rfl; exact h.ua hx)
  · exact card_pair (by rintro rfl; exact h.vb hy)

theorem Clean.cross (h : Clean u v A B) {a : V} (ha : a ∈ A) (b : V) :
    ({u,a} : Finset V) ≠ {v,b} := by
  intro H
  have : v ∈ ({u,a} : Finset V) := H.symm ▸ (show v ∈ ({v,b} : Finset V) by simp)
  simp [h.ne.symm] at this
  exact h.va (this.symm ▸ ha)

theorem pair_inj (u : V) : Function.Injective (fun a : V => ({u,a} : Finset V)) := by
  intro a b eq
  change ({u,a} : Finset V) = {u,b} at eq
  have ha : a ∈ ({u,b} : Finset V) := eq ▸ (show a ∈ ({u,a} : Finset V) by simp)
  have hb : b ∈ ({u,a} : Finset V) := eq.symm ▸ (show b ∈ ({u,b} : Finset V) by simp)
  simp at ha hb
  grind

theorem Clean.edges (h : Clean u v A B) :
    (stars u v A B).card = A.card + B.card + 1 := by
  unfold stars
  rw [card_insert_of_notMem, card_union_of_disjoint, card_image_of_injective _ (pair_inj u),
    card_image_of_injective _ (pair_inj v)]
  · exact disjoint_left.mpr (by
      intro e he hf
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      obtain ⟨y,_,eq⟩ := mem_image.mp hf
      exact h.cross hx y eq.symm)
  · intro hm
    rcases mem_union.mp hm with ha | hb
    · obtain ⟨x,hx,eq⟩ := mem_image.mp ha
      exact h.va ((pair_inj u eq) ▸ hx)
    · obtain ⟨x,hx,eq⟩ := mem_image.mp hb
      have hu : u ∈ ({v,x} : Finset V) := eq.symm ▸ (show u ∈ ({u,v} : Finset V) by simp)
      simp [h.ne] at hu
      exact h.ub (hu.symm ▸ hx)

/-- Any maximal singleton forces the entire graph into the two-star form. -/
theorem decompose (hs : Simple G) {e : Finset V} (hm : Maximal G {e}) :
    ∃ u v A B, Clean u v A B ∧ G = stars u v A B := by
  have he := hm.1 (mem_singleton_self e)
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp (hs e he)
  let N := fun a : V => (verts G).filter fun z => z ≠ u ∧ z ≠ v ∧ ({a,z} : Finset V) ∈ G
  refine ⟨u,v,N u,N v,⟨ne,by simp [N],by simp [N],by simp [N],by simp [N]⟩,?_⟩
  ext f
  rw [mem_stars]
  constructor
  · intro hf
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (hs f hf)
    have hx : x ∈ verts G := mem_biUnion.mpr ⟨_,hf,show x ∈ ({x,y} : Finset V) by simp⟩
    have hy : y ∈ verts G := mem_biUnion.mpr ⟨_,hf,show y ∈ ({x,y} : Finset V) by simp⟩
    obtain ⟨g,hg,z,hz,hzg⟩ := hm.2.2 _ hf
    rw [mem_singleton] at hg
    subst g
    simp only [mem_insert, mem_singleton] at hz hzg
    have hf' : ({y,x} : Finset V) ∈ G := by rw [pair_comm]; exact hf
    simp only [N,mem_filter]
    grind [Finset.pair_comm]
  · rintro (rfl | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact he
    · exact (mem_filter.mp hx).2.2.2
    · exact (mem_filter.mp hx).2.2.2

end Extrema
