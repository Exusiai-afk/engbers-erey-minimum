import Extrema.Basic

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G P Q S : Graph V} {e A B : Finset V} {t : ℕ}

theorem mem_verts {x : V} : x ∈ verts P ↔ ∃ e ∈ P, x ∈ e := by simp [verts]

theorem verts_mono (h : S ⊆ P) : verts S ⊆ verts P := by
  intro x hx
  obtain ⟨e,he,hx⟩ := mem_verts.mp hx
  exact mem_verts.mpr ⟨e,h he,hx⟩

theorem Matching.outside (hp : Matching P) (hs : S ⊆ P) (hb : B ∈ P) (hno : B ∉ S)
    {x : V} (hx : x ∈ B) : x ∉ verts S := by
  intro h
  obtain ⟨f,hf,xf⟩ := mem_verts.mp h
  exact hno ((hp _ (hs hf) _ hb _ xf hx) ▸ hf)

theorem Simple.pair (hs : Simple G) (he : e ∈ G) {x : V} (hx : x ∈ e) :
    ∃ a, x ≠ a ∧ e = {x,a} := by
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (hs e he)
  simp at hx
  rcases hx with rfl | rfl
  · exact ⟨_,ne,rfl⟩
  · exact ⟨_,ne.symm,pair_comm _ _⟩

def level (G : Graph V) (t : ℕ) := (family G).filter fun M => M.card = t

@[simp] theorem mem_level : P ∈ level G t ↔ Maximal G P ∧ P.card = t := by
  simp [level]

structure Full (G P : Graph V) : Prop where
  sub : P ⊆ G
  mat : Matching P
  cover : verts G ⊆ verts P

theorem full_of_level (hs : Simple G) (hn : (verts G).card = 2*t)
    (hp : P ∈ level G t) : Full G P := by
  obtain ⟨hm,hc⟩ := mem_level.mp hp
  refine ⟨hm.1,hm.2.1,?_⟩
  suffices verts P = verts G by exact this.ge
  apply eq_of_subset_of_card_le (verts_mono hm.1)
  have pair : (P : Set (Finset V)).PairwiseDisjoint id :=
    fun e he f hf ne => disjoint_left.mpr fun {x} xe xf => ne (hm.2.1 e he f hf x xe xf)
  rw [hn, verts, card_biUnion pair]
  simp only [id_eq]
  rw [sum_congr rfl (fun e he => hs e (hm.1 he)), sum_const, smul_eq_mul,hc,Nat.mul_comm]

/-- Delete the edges incident with e, then insert e. -/
def flipEdge (P : Graph V) (e : Finset V) : Graph V :=
  insert e (P.filter fun f => Disjoint f e)

@[simp] theorem mem_flip : A ∈ flipEdge P e ↔ A = e ∨ A ∈ P ∧ Disjoint A e := by
  simp [flipEdge]

theorem flip_matching (hp : Matching P) (e : Finset V) : Matching (flipEdge P e) := by
  intro a ha b hb x hx hy
  rcases mem_flip.mp ha with rfl | ⟨ma,da⟩ <;> rcases mem_flip.mp hb with rfl | ⟨mb,db⟩
  · rfl
  · exact (disjoint_left.mp db hy hx).elim
  · exact (disjoint_left.mp da hx hy).elim
  · exact hp _ ma _ mb _ hx hy

theorem flip_facts (hs : Simple G) (hp : Full G P) {x a y b : V}
    (ha : ({x,a} : Finset V) ∈ P) (hb : ({y,b} : Finset V) ∈ P)
    (ne : ({x,a} : Finset V) ≠ {y,b}) (he : ({x,y} : Finset V) ∈ G)
    (miss : ({a,b} : Finset V) ∉ G) :
    Maximal G (flipEdge P {x,y}) ∧ (flipEdge P {x,y}).card + 1 = P.card ∧
    a ∉ verts (flipEdge P {x,y}) ∧ b ∉ verts (flipEdge P {x,y}) := by
  have xa : x ≠ a := by rintro rfl; simpa using hs _ (hp.sub ha)
  have yb : y ≠ b := by rintro rfl; simpa using hs _ (hp.sub hb)
  have ay : a ≠ y := by rintro rfl; exact ne (hp.mat _ ha _ hb a (by simp) (by simp))
  have xb : x ≠ b := by rintro rfl; exact ne (hp.mat _ ha _ hb x (by simp) (by simp))
  have ab : a ≠ b := by rintro rfl; exact ne (hp.mat _ ha _ hb a (by simp) (by simp))
  let R := flipEdge P {x,y}
  have gone : ∀ z, z ∈ verts R ↔ (z ∈ verts G ∧ z ≠ a ∧ z ≠ b) := by
    intro z
    constructor
    · intro hz
      obtain ⟨f,hf,zf⟩ := mem_verts.mp hz
      rcases mem_flip.mp hf with rfl | ⟨m,d⟩
      · refine ⟨mem_verts.mpr ⟨_,he,zf⟩,?_⟩
        simp at zf
        grind
      · refine ⟨mem_verts.mpr ⟨_,hp.sub m,zf⟩,?_,?_⟩
        · rintro rfl
          have eq := hp.mat _ m _ ha _ zf (by simp)
          exact disjoint_left.mp d (show x ∈ f by rw [eq];simp) (by simp)
        · rintro rfl
          have eq := hp.mat _ m _ hb _ zf (by simp)
          exact disjoint_left.mp d (show y ∈ f by rw [eq];simp) (by simp)
    · rintro ⟨zg,za,zb⟩
      by_cases ze : z ∈ ({x,y} : Finset V)
      · exact mem_verts.mpr ⟨_,mem_flip.mpr (.inl rfl),ze⟩
      obtain ⟨f,m,zf⟩ := mem_verts.mp (hp.cover zg)
      refine mem_verts.mpr ⟨f,mem_flip.mpr (.inr ⟨m,disjoint_left.mpr ?_⟩),zf⟩
      intro w wf we
      simp only [mem_insert,mem_singleton] at we ze
      rcases we with rfl | rfl
      · rw [hp.mat _ m _ ha _ wf (by simp)] at zf
        simp at zf
        grind
      · rw [hp.mat _ m _ hb _ wf (by simp)] at zf
        simp at zf
        grind
  refine ⟨⟨?_,flip_matching hp.mat _,?_⟩,?_,fun h => ((gone a).mp h).2.1 rfl,
    fun h => ((gone b).mp h).2.2 rfl⟩
  · intro f hf
    rcases mem_flip.mp hf with rfl | ⟨m,_⟩
    · exact he
    · exact hp.sub m
  · intro f hf
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp (hs _ hf)
    have no : i ≠ a ∧ i ≠ b ∨ j ≠ a ∧ j ≠ b := by
      by_contra! h
      have eq : ({i,j} : Finset V) = {a,b} := by grind [Finset.pair_comm]
      exact miss (eq ▸ hf)
    rcases no with hi | hj
    · obtain ⟨g,hg,hig⟩ := mem_verts.mp ((gone i).mpr ⟨mem_verts.mpr ⟨_,hf,by simp⟩,hi⟩)
      exact ⟨g,hg,i,by simp,hig⟩
    · obtain ⟨g,hg,hjg⟩ := mem_verts.mp ((gone j).mpr ⟨mem_verts.mpr ⟨_,hf,by simp⟩,hj⟩)
      exact ⟨g,hg,j,by simp,hjg⟩
  · have eq : P.filter (fun f => Disjoint f ({x,y} : Finset V)) =
        P \ ({{x,a},{y,b}} : Graph V) := by
      ext f
      simp only [mem_filter,mem_sdiff,mem_insert,mem_singleton,disjoint_left]
      constructor
      · rintro ⟨m,d⟩
        refine ⟨m,?_⟩
        rintro (rfl | rfl)
        · exact d (by simp : x ∈ ({x,a} : Finset V)) (.inl rfl)
        · exact d (by simp : y ∈ ({y,b} : Finset V)) (.inr rfl)
      · rintro ⟨m,no⟩
        refine ⟨m,?_⟩
        rintro z zf (rfl | rfl)
        · exact no (.inl (hp.mat _ m _ ha _ zf (by simp)))
        · exact no (.inr (hp.mat _ m _ hb _ zf (by simp)))
    have sub : ({{x,a},{y,b}} : Graph V) ⊆ P := insert_subset ha (singleton_subset_iff.mpr hb)
    have hc := card_le_card sub
    rw [card_pair ne] at hc
    unfold flipEdge
    rw [card_insert_of_notMem,eq,card_sdiff_of_subset sub,card_pair ne]
    · omega
    · simp [disjoint_left]

end Extrema
