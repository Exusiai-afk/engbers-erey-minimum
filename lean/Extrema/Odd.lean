import Extrema.Augment

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {M N G : Graph V} {t : ℕ}

theorem extend_maximal (hs : Simple G) (m : Maximal G M) (sub : N ⊆ G) (mat : Matching N)
    {k : ℕ} (a : M.card ≤ k) (b : k ≤ N.card) : ∃ R, Maximal G R ∧ R.card = k := by
  induction k, a using Nat.le_induction with
  | base => exact ⟨_,m,rfl⟩
  | succ k _ ih =>
    obtain ⟨L,h,c⟩ := ih (by omega)
    obtain ⟨R,s,r,cr,keep⟩ := augment_one hs h.1 sub h.2.1 mat (by omega)
    refine ⟨R,⟨s.trans (union_subset h.1 sub),r,?_⟩,by omega⟩
    intro e he
    obtain ⟨f,hf,x,xe,xf⟩ := h.2.2 _ he
    obtain ⟨g,hg,xg⟩ := mem_verts.mp (keep (mem_verts.mpr ⟨_,hf,xf⟩))
    exact ⟨g,hg,x,xe,xg⟩

/-- An independent triple whose deletion leaves a perfect matching.
The equality specifies the whole vertex set covered by that matching. -/
def BadTriple (G : Graph V) : Prop :=
  ∃ S ⊆ verts G, S.card = 3 ∧ (∀ e ∈ G, ¬ e ⊆ S) ∧
    ∃ M ⊆ G, Matching M ∧ verts M = verts G \ S

theorem bad_iff (hs : Simple G) (hn : (verts G).card = 2*t+1) :
    BadTriple G ↔ ∃ M, Maximal G M ∧ M.card+1 = t := by
  constructor
  · rintro ⟨S,sub,c,ind,M,m,mat,vs⟩
    have size := mat.coverSize hs m
    rw [vs,card_sdiff_of_subset sub,hn,c] at size
    have large := card_le_card sub
    refine ⟨M,⟨m,mat,?_⟩,by omega⟩
    intro e he
    obtain ⟨x,xe,xs⟩ := not_subset.mp (ind e he)
    have xm : x ∈ verts M := by
      rw [vs]
      exact mem_sdiff.mpr ⟨mem_verts.mpr ⟨_,he,xe⟩,xs⟩
    obtain ⟨f,hf,xf⟩ := mem_verts.mp xm
    exact ⟨f,hf,x,xe,xf⟩
  · rintro ⟨M,m,c⟩
    have sub := verts_mono m.1
    refine ⟨verts G \ verts M,sdiff_subset,?_,?_,M,m.1,m.2.1,?_⟩
    · rw [card_sdiff_of_subset sub,hn,m.2.1.coverSize hs m.1]
      omega
    · intro e he inc
      obtain ⟨f,hf,x,xe,xf⟩ := m.2.2 _ he
      exact (mem_sdiff.mp (inc xe)).2 (mem_verts.mpr ⟨_,hf,xf⟩)
    · ext x
      simp only [mem_sdiff]
      grind

theorem odd_all (hs : Simple G) (hn : (verts G).card = 2*t+1) :
    mean G = (t:ℚ) ↔ ∀ M ∈ family G, M.card = t := by
  have pos : (0:ℚ) < (family G).card := by exact_mod_cast family_pos hs
  rw [mean,div_eq_iff pos.ne']
  constructor
  · intro eq M m
    have count : total G = t * (family G).card := by exact_mod_cast eq
    by_contra no
    have lt : total G < ∑ _M ∈ family G, t := by
      apply sum_lt_sum
      · intro A a
        have := twice_card_le hs (mem_family.mp a)
        omega
      · have := twice_card_le hs (mem_family.mp m)
        exact ⟨M,m,by omega⟩
    simp [count,Nat.mul_comm] at lt
  · intro h
    unfold total
    rw [sum_congr rfl h,sum_const,smul_eq_mul,Nat.mul_comm,Nat.cast_mul]

/-- The recognition criterion in §5, without any restriction on cycle rank. -/
theorem odd_recognition (hs : Simple G) (hn : (verts G).card = 2*t+1) :
    mean G = (t:ℚ) ↔ (∃ N ⊆ G, Matching N ∧ N.card = t) ∧ ¬ BadTriple G := by
  rw [odd_all hs hn,bad_iff hs hn]
  constructor
  · intro h
    obtain ⟨N,m⟩ := card_pos.mp (family_pos hs)
    have mn := mem_family.mp m
    refine ⟨⟨N,mn.1,mn.2.1,h _ m⟩,?_⟩
    rintro ⟨M,hm,c⟩
    have := h M (mem_family.mpr hm)
    omega
  · rintro ⟨⟨N,sub,mat,c⟩,no⟩ M m
    have hm := mem_family.mp m
    have := twice_card_le hs hm
    by_contra ne
    obtain ⟨R,hR,cr⟩ := extend_maximal hs hm sub mat (k:=t-1) (by omega) (by omega)
    exact no ⟨R,hR,by omega⟩

end Extrema
