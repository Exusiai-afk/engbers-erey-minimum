import Extrema.Masks
namespace Extrema
open Finset
variable {V W U : Type} [DecidableEq V] [DecidableEq W] [DecidableEq U]
  {G M : Graph V} {H : Graph W} {f : V → W} {g : W → U}

def rename (f : V → W) (G : Graph V) : Graph W := G.image (Finset.image f)

/-- A graph isomorphism on the vertices used by the two graphs.
The value of f on labels outside the source graph is immaterial. -/
def CopyOf (H : Graph W) (G : Graph V) : Prop :=
  ∃ f : V → W, Set.InjOn f (verts G) ∧ rename f G = H

theorem verts_rename : verts (rename f G) = (verts G).image f := by
  ext y
  simp only [mem_verts,rename,mem_image]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,m⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact ⟨_,⟨_,he,hx⟩,rfl⟩
  · rintro ⟨x,⟨e,he,hx⟩,rfl⟩
    exact ⟨_,⟨_,he,rfl⟩,mem_image_of_mem f hx⟩

omit [DecidableEq V] in
theorem rename_comp : rename g (rename f G) = rename (g ∘ f) G := by
  simp [rename,image_image,Function.comp_def]

theorem rename_id {f : V → V} (h : ∀ x ∈ verts G, f x = (x : V)) :
    rename f G = G := by
  unfold rename
  conv => rhs; rw [← image_id (s:=G)]
  apply image_congr
  intro e he
  change e.image f = e
  conv => rhs; rw [← image_id (s:=e)]
  exact image_congr fun x hx => h _ (Small.subverts he hx)

theorem CopyOf.trans {K : Graph U} (h : CopyOf K H) (i : CopyOf H G) : CopyOf K G := by
  obtain ⟨f,inj,rfl⟩ := i
  obtain ⟨g,j,rfl⟩ := h
  rw [verts_rename] at j
  refine ⟨g ∘ f,?_,rename_comp.symm⟩
  intro x hx y hy eq
  exact inj hx hy (j (mem_image_of_mem f hx) (mem_image_of_mem f hy) eq)

theorem rename_right [Nonempty V] (inj : Set.InjOn f (verts G)) :
    ∃ r : W → V, Set.InjOn r (verts (rename f G)) ∧ ∀ x ∈ verts G, r (f x) = x := by
  classical
  let r := Function.invFunOn f (verts G : Set V)
  have left : ∀ x ∈ verts G, r (f x) = x := fun _ h => inj.leftInvOn_invFunOn h
  refine ⟨r,?_,left⟩
  rw [verts_rename]
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  rw [left _ hx,left _ hy]
  exact congrArg f

theorem CopyOf.symm [Nonempty V] (h : CopyOf H G) : CopyOf G H := by
  obtain ⟨f,inj,rfl⟩ := h
  obtain ⟨r,j,l⟩ := rename_right inj
  exact ⟨r,j,by rw [rename_comp];exact rename_id l⟩

theorem edge_inj (inj : Set.InjOn f (verts G)) (sub : M ⊆ G) :
    Set.InjOn (Finset.image f) (↑M : Set (Finset V)) := by
  intro e he d hd eq
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,yx⟩ := mem_image.mp (eq ▸ mem_image_of_mem f hx : f x ∈ d.image f)
    exact inj (Small.subverts (sub hd) hy) (Small.subverts (sub he) hx) yx ▸ hy
  · intro hx
    obtain ⟨y,hy,yx⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem f hx : f x ∈ e.image f)
    exact inj (Small.subverts (sub he) hy) (Small.subverts (sub hd) hx) yx ▸ hy

theorem rename_match (inj : Set.InjOn f (verts G)) (m : Maximal G M) :
    Maximal (rename f G) (rename f M) := by
  refine ⟨image_subset_image m.1,?_,?_⟩
  · intro a ha b hb x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,eq⟩ := mem_image.mp hy
    have vu := inj (Small.subverts (m.1 hd) hv) (Small.subverts (m.1 he) hu) eq
    subst v
    rw [m.2.1 _ he _ hd _ hu hv]
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨d,hd,u,hu,hv⟩ := m.2.2 _ he
    exact ⟨_,mem_image_of_mem _ hd,_,mem_image_of_mem f hu,mem_image_of_mem f hv⟩

theorem CopyOf.mean_eq [Nonempty V] (h : CopyOf H G) : mean H = mean G := by
  obtain ⟨f,inj,rfl⟩ := h
  obtain ⟨r,j,left⟩ := rename_right inj
  have inv : ∀ M ∈ family G, rename r (rename f M) = M := by
    intro M hm
    rw [rename_comp]
    exact rename_id fun _ hx => left _ (verts_mono (mem_family.mp hm).1 hx)
  have fi : Set.InjOn (rename f) (↑(family G) : Set (Graph V)) := by
    intro M hm N hn eq
    exact (inv M hm).symm.trans ((congrArg (rename r) eq).trans (inv N hn))
  have fam : family (rename f G) = (family G).image (rename f) := by
    ext L
    rw [mem_image]
    constructor
    · intro m
      have hh := rename_match j (mem_family.mp m)
      rw [rename_comp,rename_id (f:=r ∘ f) left] at hh
      refine ⟨_,mem_family.mpr hh,?_⟩
      rw [rename_comp]
      apply rename_id
      intro y hy
      have := verts_mono (mem_family.mp m).1 hy
      rw [verts_rename] at this
      obtain ⟨x,hx,rfl⟩ := mem_image.mp this
      simp [left _ hx]
    · rintro ⟨M,hm,rfl⟩
      exact mem_family.mpr (rename_match inj (mem_family.mp hm))
  unfold mean total
  rw [fam,card_image_iff.mpr fi,sum_image fi]
  have sums : ∀ M ∈ family G, (rename f M).card = M.card :=
    fun M m => card_image_iff.mpr (edge_inj inj (mem_family.mp m).1)
  rw [sum_congr rfl sums]

end Extrema
