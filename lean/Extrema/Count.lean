import Extrema.Stars

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {u v : V} {A B : Finset V} {M : Graph V}

theorem stars_flip (u v : V) (A B : Finset V) :
    stars u v A B = stars v u B A := by
  unfold stars
  rw [pair_comm u v, union_comm]

omit [DecidableEq V] in
theorem Clean.flip (h : Clean u v A B) : Clean v u B A :=
  ⟨h.ne.symm,h.vb,h.va,h.ub,h.ua⟩

def choices (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B) \ ((A ∩ B).image fun x => (x,x))

@[simp] theorem mem_choices {x y : V} :
    (x,y) ∈ choices A B ↔ x ∈ A ∧ y ∈ B ∧ x ≠ y := by
  simp [choices]
  grind

theorem choices_size (A B : Finset V) :
    (choices A B).card + (A ∩ B).card = A.card * B.card := by
  have sub : ((A ∩ B).image fun x => (x,x)) ⊆ A ×ˢ B := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (mem_inter.mp hx)
  have hc := card_le_card sub
  have inj : Function.Injective (fun x : V => (x,x)) := by intro x y he; exact (Prod.mk.inj he).1
  unfold choices
  rw [card_sdiff_of_subset sub, ← card_product, ← card_image_of_injective _ inj]
  exact Nat.sub_add_cancel hc

def two (u v : V) (p : V × V) : Graph V := {{u,p.1},{v,p.2}}

theorem Clean.two_card (h : Clean u v A B) {p : V × V} (hp : p ∈ choices A B) :
    (two u v p).card = 2 := by
  rcases p with ⟨x,y⟩
  exact card_pair (h.cross (mem_choices.mp hp).1 y)

theorem Clean.two_inj (h : Clean u v A B) :
    Set.InjOn (two u v) (choices A B) := by
  rintro ⟨x,y⟩ hp ⟨a,b⟩ hq eq
  have ha := (mem_choices.mp hq).1
  have hx := (mem_choices.mp hp).1
  have hu : ({u,x} : Finset V) ∈ two u v (a,b) := by rw [← eq]; simp [two]
  have hv : ({v,y} : Finset V) ∈ two u v (a,b) := by rw [← eq]; simp [two]
  simp only [two,mem_insert,mem_singleton] at hu hv
  exact Prod.ext (pair_inj u (hu.resolve_right (h.cross hx b)))
    (pair_inj v (hv.resolve_left (Ne.symm (h.cross ha y))))

theorem Clean.two_max (h : Clean u v A B) {p : V × V} (hp : p ∈ choices A B) :
    Maximal (stars u v A B) (two u v p) := by
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hy,ne⟩ := mem_choices.mp hp
  have ux : u ≠ y := by rintro rfl; exact h.ub hy
  have vy : v ≠ x := by rintro rfl; exact h.va hx
  have uv := h.ne
  refine ⟨?_,?_,?_⟩
  · intro e he
    simp only [two,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_stars.mpr (.inr (.inl ⟨x,hx,rfl⟩))
    · exact mem_stars.mpr (.inr (.inr ⟨y,hy,rfl⟩))
  · intro a ha b hb z za zb
    simp only [two,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at za zb <;> grind
  · intro e he
    rcases mem_stars.mp he with rfl | ⟨a,_,rfl⟩ | ⟨a,_,rfl⟩
    · exact ⟨{u,x},by simp [two],u,by simp,by simp⟩
    · exact ⟨{u,x},by simp [two],u,by simp,by simp⟩
    · exact ⟨{v,y},by simp [two],v,by simp,by simp⟩

theorem center_max (u v : V) (A B : Finset V) :
    Maximal (stars u v A B) {{u,v}} := by
  refine ⟨singleton_subset_iff.mpr (by simp),?_,?_⟩
  · simp [Matching]
  · intro e he
    refine ⟨{u,v},by simp,?_⟩
    rcases mem_stars.mp he with rfl | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact ⟨u,by simp,by simp⟩
    · exact ⟨u,by simp,by simp⟩
    · exact ⟨v,by simp,by simp⟩

theorem Clean.has_left (h : Clean u v A B) (hc : 2 ≤ (A ∩ B).card)
    (hm : Maximal (stars u v A B) M) (no : ({u,v} : Finset V) ∉ M) :
    ∃ a ∈ A, ({u,a} : Finset V) ∈ M := by
  by_contra hn
  have force : ∀ a ∈ A ∩ B, ({v,a} : Finset V) ∈ M := by
    intro a ha
    have ax := (mem_inter.mp ha).1
    have va : v ≠ a := by rintro rfl; exact h.va ax
    obtain ⟨f,hf,z,hz,hzf⟩ := hm.2.2 {u,a} (mem_stars.mpr (.inr (.inl ⟨a,ax,rfl⟩)))
    rcases mem_stars.mp (hm.1 hf) with rfl | ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
    · exact (no hf).elim
    · exact (hn ⟨x,hx,hf⟩).elim
    · have uy : u ≠ y := by rintro rfl; exact h.ub hy
      have uv := h.ne
      simp only [mem_insert,mem_singleton] at hz hzf
      have : a = y := by grind
      exact this.symm ▸ hf
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hc
  exact ne (pair_inj v (hm.2.1 _ (force a ha) _ (force b hb) v (by simp) (by simp)))

theorem Clean.all (h : Clean u v A B) (hc : 2 ≤ (A ∩ B).card) :
    family (stars u v A B) = insert {{u,v}} ((choices A B).image (two u v)) := by
  ext M
  rw [mem_family, mem_insert, mem_image]
  constructor
  · intro hm
    by_cases h0 : ({u,v} : Finset V) ∈ M
    · exact .inl ((maximal_iff h.simple).mp (center_max u v A B) |>.2.2 M
        (singleton_subset_iff.mpr h0) hm.1 hm.2.1)
    obtain ⟨a,ha,ma⟩ := h.has_left hc hm h0
    obtain ⟨b,hb,mb⟩ := h.flip.has_left (by rw [inter_comm]; exact hc)
      (by rw [stars_flip]; exact hm) (by rw [pair_comm]; exact h0)
    have ne : a ≠ b := by
      rintro rfl
      exact h.cross ha _ (hm.2.1 _ ma _ mb a (by simp) (by simp))
    have hp := mem_choices.mpr ⟨ha,hb,ne⟩
    refine .inr ⟨(a,b),hp,Eq.symm (((maximal_iff h.simple).mp (h.two_max hp)).2.2 M ?_ hm.1 hm.2.1)⟩
    exact insert_subset ma (singleton_subset_iff.mpr mb)
  · rintro (rfl | ⟨p,hp,rfl⟩)
    · exact center_max u v A B
    · exact h.two_max hp

theorem Clean.counts (h : Clean u v A B) (hc : 2 ≤ (A ∩ B).card) :
    (family (stars u v A B)).card = (choices A B).card + 1 ∧
    total (stars u v A B) = (choices A B).card * 2 + 1 := by
  have no : ({{u,v}} : Graph V) ∉ (choices A B).image (two u v) := by
    intro he
    obtain ⟨p,hp,eq⟩ := mem_image.mp he
    have hh := h.two_card hp
    simp [eq] at hh
  unfold total
  rw [h.all hc, card_insert_of_notMem no, card_image_iff.mpr h.two_inj, sum_insert no,
      sum_image h.two_inj, sum_congr rfl (fun _ hp => h.two_card hp)]
  simp [Nat.add_comm]

end Extrema
