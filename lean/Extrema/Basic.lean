import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
/-!
Finite simple graphs are given by their edge sets. Each edge is a two-element
finset. The vertex set is the union of edges (connected graphs of order ≥ 2
have no isolated vertices). Everything about maximal matchings below is
defined directly on these finite sets.
-/
namespace Extrema
open Finset
variable {V : Type} [DecidableEq V]

abbrev Graph (V : Type) := Finset (Finset V)

def verts (G : Graph V) := G.biUnion id

def Simple (G : Graph V) : Prop := ∀ e ∈ G, e.card = 2

def Connected (G : Graph V) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ⊂ verts G →
    ∃ e ∈ G, (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)

def Matching (M : Graph V) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ x ∈ e, x ∈ f → e = f

def Maximal (G M : Graph V) : Prop :=
  M ⊆ G ∧ Matching M ∧ ∀ e ∈ G, ∃ f ∈ M, ∃ x ∈ e, x ∈ f

instance (G M : Graph V) : Decidable (Maximal G M) := by
  unfold Maximal Matching
  infer_instance

def family (G : Graph V) := G.powerset.filter (Maximal G)
def total (G : Graph V) := ∑ M ∈ family G, M.card

/-- Rational average. The denominator is positive by family_pos. -/
def mean (G : Graph V) : ℚ := (total G : ℚ) / (family G).card

variable {G M : Graph V}

@[simp] theorem mem_family : M ∈ family G ↔ Maximal G M := by
  simp only [family, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1,h⟩⟩

theorem maximal_iff (hs : Simple G) :
    Maximal G M ↔ M ⊆ G ∧ Matching M ∧
      ∀ N : Graph V, M ⊆ N → N ⊆ G → Matching N → N = M := by
  constructor
  · rintro ⟨sub, h, hmax⟩
    refine ⟨sub, h, fun N hMN hNG hn => Subset.antisymm ?_ hMN⟩
    intro e he
    obtain ⟨f, hf, x, xe, xf⟩ := hmax e (hNG he)
    exact (hn e he f (hMN hf) x xe xf).symm ▸ hf
  · rintro ⟨sub, h, hmax⟩
    refine ⟨sub,h,?_⟩
    intro e he
    by_contra hn
    have hi : Matching (insert e M) := by
      intro a ha b hb x xa xb
      rcases mem_insert.mp ha with rfl | haM <;> rcases mem_insert.mp hb with rfl | hbM
      · rfl
      · exact (hn ⟨b,hbM,x,xa,xb⟩).elim
      · exact (hn ⟨a,haM,x,xb,xa⟩).elim
      · exact h a haM b hbM x xa xb
    have hmem : e ∈ M := by
      have hh := hmax _ (subset_insert e M) (insert_subset he sub) hi
      exact hh ▸ mem_insert_self e M
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [hs e he]; decide)
    exact hn ⟨e,hmem,x,hx,hx⟩

theorem family_pos (hs : Simple G) : 0 < (family G).card := by
  let S := G.powerset.filter (fun m => ∀ e ∈ m, ∀ f ∈ m, ∀ x ∈ e, x ∈ f → e = f)
  have he : ∅ ∈ S := by simp [S]
  obtain ⟨M, hM, best⟩ := exists_max_image S Finset.card ⟨_, he⟩
  obtain ⟨sub, hm⟩ := mem_filter.mp hM
  refine card_pos.mpr ⟨M, mem_family.mpr ((maximal_iff hs).mpr
    ⟨mem_powerset.mp sub, hm, fun N hMN hNG hn => ?_⟩)⟩
  exact (eq_of_subset_of_card_le hMN (best _ (mem_filter.mpr ⟨mem_powerset.mpr hNG,hn⟩))).symm

theorem twice_card_le (hs : Simple G) (h : Maximal G M) :
    2 * M.card ≤ (verts G).card := by
  have sub : verts M ⊆ verts G := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨e,h.1 he,hx⟩
  have pair : (M : Set (Finset V)).PairwiseDisjoint id := by
    intro e he f hf ne
    exact disjoint_left.mpr fun {x} xe xf => ne (h.2.1 e he f hf x xe xf)
  have hc := card_le_card sub
  unfold verts at hc
  rw [card_biUnion pair] at hc
  simp only [id_eq] at hc
  rw [sum_congr rfl (fun e he => hs e (h.1 he)), sum_const, smul_eq_mul,
    Nat.mul_comm] at hc
  exact hc

theorem odd_upper (hs : Simple G) {t : ℕ} (ht : (verts G).card = 2*t+1) :
    total G ≤ t * (family G).card := by
  calc
    _ ≤ ∑ _M ∈ family G, t := by
      apply sum_le_sum
      intro M hM
      have := twice_card_le hs (mem_family.mp hM)
      omega
    _ = _ := by simp [Nat.mul_comm]

end Extrema
