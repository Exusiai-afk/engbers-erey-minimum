import Extrema.Count

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V} {n k : ℕ}

/-- The two centres have nested outer neighbourhoods. In particular
one centre is adjacent to every other vertex. -/
def Book (G : Graph V) : Prop :=
  ∃ u v A B, Clean u v A B ∧ G = stars u v A B ∧ B ⊆ A

def lower (n k : ℕ) : ℚ := 2 - 1 / ((k * (n - 3) : ℕ) + 1 : ℚ)

theorem no_singleton (hs : Simple G) (hne : G.Nonempty)
    (h : ¬ ∃ e, Maximal G {e}) : 2 ≤ mean G := by
  have two : 2 * (family G).card ≤ total G := by
    calc
      _ = ∑ _M ∈ family G, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro M hM
        have hm := mem_family.mp hM
        obtain ⟨e,he⟩ := hne
        obtain ⟨f,hf,_⟩ := hm.2.2 _ he
        have hp := card_pos.mpr (show M.Nonempty from ⟨f,hf⟩)
        have h1 : M.card ≠ 1 := by
          intro h1
          obtain ⟨g,rfl⟩ := card_eq_one.mp h1
          exact h ⟨g,hm⟩
        omega
  apply (le_div_iff₀ (by exact_mod_cast family_pos hs : (0 : ℚ) < (family G).card)).mpr
  exact_mod_cast two

variable {u v : V} {A B : Finset V}

theorem Clean.data (h : Clean u v A B) (hn : (verts (stars u v A B)).card = n)
    (he : (stars u v A B).card + 1 = n + k) (hk : 2 ≤ k) :
    (A ∩ B).card = k ∧
    (choices A B).card = k * (n-3) + (A.card-k) * (B.card-k) := by
  rw [h.vertices] at hn
  rw [h.edges] at he
  have hi := card_union_add_card_inter A B
  have ia := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  have ib := card_le_card (inter_subset_right (s₁ := A) (s₂ := B))
  have e : (A ∩ B).card = k := by omega
  refine ⟨e,?_⟩
  have ca := choices_size A B
  rw [e] at ca
  have ea : A.card = k + (A.card-k) := by omega
  have eb : B.card = k + (B.card-k) := by omega
  rw [ea,eb] at ca
  have en : (n-3) + 1 = k + (A.card-k) + (B.card-k) := by omega
  nlinarith [congrArg (fun z : ℕ => k*z) en]

theorem Clean.mean_eq (h : Clean u v A B) (hc : 2 ≤ (A ∩ B).card) :
    mean (stars u v A B) = 2 - 1 / ((choices A B).card + 1 : ℚ) := by
  unfold mean
  rw [(h.counts hc).1,(h.counts hc).2]
  push_cast
  field_simp
  ring

/-- All cycle ranks k ≥ 2. Connectedness is implicit only in the convention
that vertices are exactly the endpoints of edges. No connectivity assumption is needed. -/
theorem minimum (hs : Simple G) (hn : (verts G).card = n)
    (he : G.card + 1 = n + k) (hk : 2 ≤ k) :
    lower n k ≤ mean G ∧ (mean G = lower n k ↔ Book G) := by
  have book_eq : Book G → mean G = lower n k := by
    rintro ⟨u,v,A,B,h,rfl,sub⟩
    obtain ⟨hi,hc⟩ := h.data hn he hk
    have be : B.card = k := by rwa [inter_eq_right.mpr sub] at hi
    rw [h.mean_eq (hi.symm ▸ hk), hc, be, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    rfl
  refine ⟨?_,?_,book_eq⟩
  · by_cases s : ∃ e, Maximal G {e}
    · obtain ⟨e,hm⟩ := s
      obtain ⟨u,v,A,B,h,rfl⟩ := decompose hs hm
      obtain ⟨hi,hc⟩ := h.data hn he hk
      rw [h.mean_eq (hi.symm ▸ hk),hc]
      unfold lower
      apply sub_le_sub_left
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simp
      positivity
    · have hne := card_pos.mp (show 0 < G.card by omega)
      unfold lower
      refine le_trans (sub_le_self _ ?_) (no_singleton hs hne s)
      exact le_of_lt (div_pos (by decide) (by positivity))
  · intro eq
    have hne := card_pos.mp (show 0 < G.card by omega)
    have s : ∃ e, Maximal G {e} := by
      by_contra no
      have m := no_singleton hs hne no
      rw [eq] at m
      refine (not_lt.mpr m) (sub_lt_self _ ?_)
      exact div_pos (by decide) (by positivity)
    obtain ⟨e,hm⟩ := s
    obtain ⟨u,v,A,B,h,rfl⟩ := decompose hs hm
    obtain ⟨hi,hc⟩ := h.data hn he hk
    rw [h.mean_eq (hi.symm ▸ hk),hc] at eq
    unfold lower at eq
    have z : (A.card-k) * (B.card-k) = 0 := by
      by_contra hz
      have lt : (k * (n-3) : ℕ) < k * (n-3) + (A.card-k) * (B.card-k) := by omega
      apply (ne_of_gt _) eq
      apply sub_lt_sub_left
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul,one_mul,add_lt_add_iff_right]
      exact_mod_cast lt
    rcases mul_eq_zero.mp z with ha | hb
    · refine ⟨v,u,B,A,h.flip,stars_flip u v A B,?_⟩
      exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))
    · refine ⟨u,v,A,B,h,rfl,?_⟩
      exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega))

theorem Book.connected (h : Book G) : Connected G := by
  obtain ⟨u,v,A,B,h,rfl,sub⟩ := h
  have all : ∀ x ∈ verts (stars u v A B), x ≠ u → ({u,x} : Finset V) ∈ stars u v A B := by
    rw [verts_stars,union_eq_left.mpr sub]
    intro x hx ne
    simp only [mem_insert] at hx
    rcases hx with rfl | rfl | ax
    · contradiction
    · exact mem_stars.mpr (.inl rfl)
    · exact mem_stars.mpr (.inr (.inl ⟨x,ax,rfl⟩))
  intro S hS hsub
  by_cases hu : u ∈ S
  · obtain ⟨x,hx,no⟩ := (ssubset_iff_of_subset hsub.1).mp hsub
    exact ⟨_,all x hx (by grind),⟨u,by simp,hu⟩,x,by simp,no⟩
  · obtain ⟨x,hx⟩ := hS
    exact ⟨_,all x (hsub.1 hx) (by grind),⟨x,by simp,hx⟩,u,by simp,hu⟩

theorem lower_attained (hk : 2 ≤ k) (hn : k + 2 ≤ n) :
    ∃ G : Graph ℕ, Simple G ∧ Connected G ∧ (verts G).card = n ∧
      G.card + 1 = n + k ∧ mean G = lower n k := by
  let A := (range (n-2)).image (fun x => x+2)
  let B := (range k).image (fun x => x+2)
  have hc : Clean 0 1 A B := by
    constructor <;> simp [A,B]
  have sub : B ⊆ A := image_subset_image (range_mono (by omega))
  have b : Book (stars 0 1 A B) := ⟨0,1,A,B,hc,rfl,sub⟩
  have inj : Function.Injective (fun x : ℕ => x+2) := by intro x y he; exact Nat.add_right_cancel he
  have ca : A.card = n-2 := by unfold A; rw [card_image_of_injective _ inj, card_range]
  have cb : B.card = k := by unfold B; rw [card_image_of_injective _ inj, card_range]
  have nv : (verts (stars 0 1 A B)).card = n := by
    rw [hc.vertices,union_eq_left.mpr sub,ca]
    omega
  have ne : (stars 0 1 A B).card + 1 = n+k := by
    rw [hc.edges,ca,cb]
    omega
  exact ⟨_,hc.simple,b.connected,nv,ne,(minimum hc.simple nv ne hk).2.mpr b⟩

end Extrema
