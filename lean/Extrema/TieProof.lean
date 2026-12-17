import TieSearch
import Extrema.Rename
import Extrema.ScanProof

namespace Extrema.Small
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V} {f : V → ℕ} {l : List (Finset V)}
    {p q n : ℕ} {h : Pattern} {g a : List ℕ}

def decode (h : Pattern) : Graph ℕ := h.toFinset.image fun e => {e.1,e.2}

theorem certificate_of_search {fuel : ℕ} (ok : tryLabels n h g fuel a = true) :
    ∃ b, certificate n h g b = true := by
  induction fuel generalizing a with
  | zero => exact ⟨a,ok⟩
  | succ fuel ih =>
    rw [tryLabels,List.any_eq_true] at ok
    obtain ⟨i,_,hi⟩ := ok
    rw [Bool.and_eq_true] at hi
    exact ih hi.2

theorem certificate_inj (ok : certificate n h g a = true) :
    Set.InjOn (mapAt a) (↑(range n) : Set ℕ) := by
  rw [certificate,Bool.and_eq_true] at ok
  have nd := of_decide_eq_true ok.1
  apply card_image_iff.mp
  have eq : ((List.range n).map (mapAt a)).toFinset = (range n).image (mapAt a) := by
    ext; simp
  rw [← eq,List.toFinset_card_of_nodup nd,List.length_map,List.length_range,card_range]

omit [DecidableEq V] in
theorem same_bits {e : Finset V} {s : Finset ℕ} (eq : bits f e = bits id s) :
    e.image f = s := by
  ext i
  rw [mem_image,← hasBit,eq,hasBit]
  simp

/-- Acceptance supplies a concrete isomorphism. No assumption on the
completeness or ordering of the permutation search is needed. -/
theorem certificate_copy [Nonempty V] (base : Base (decode h) n) (count : G.card = n+2)
    (inj : Set.InjOn f (verts G)) (eq : l.toFinset = G)
    (ok : certificate n h (l.map (bits f)) a = true) : CopyOf G (decode h) := by
  have perm : Set.InjOn (mapAt a) (verts (decode h)) := by
    rw [base.vs]; exact certificate_inj ok
  have sub : rename (mapAt a) (decode h) ⊆ rename f G := by
    intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hs
    rw [certificate,Bool.and_eq_true] at ok
    have mem := List.all_eq_true.mp ok.2 _ (List.mem_toFinset.mp ij)
    rw [List.contains_iff,List.mem_map] at mem
    obtain ⟨b,hb,be⟩ := mem
    refine mem_image.mpr ⟨b,eq ▸ List.mem_toFinset.mpr hb,same_bits ?_⟩
    rw [image_insert,image_singleton,bits_pair]
    exact be
  have same := eq_of_subset_of_card_le sub (by
    unfold rename
    rw [card_image_iff.mpr (edge_inj inj (Subset.refl G)),
      card_image_iff.mpr (edge_inj perm (Subset.refl _)),base.edges,count])
  have iso : CopyOf (rename f G) G := ⟨f,inj,rfl⟩
  exact iso.symm.trans ⟨_,perm,same⟩

theorem tie_sound [Nonempty V] (base : Base (decode h) n) (count : G.card = n+2)
    (hs : Simple G) (inj : Set.InjOn f (verts G)) (nd : l.Nodup) (eq : l.toFinset = G)
    (pos : 0 < q) (val : mean G = (p:ℚ)/q)
    (ok : tie n p q h (l.map (bits f)) = true) : CopyOf G (decode h) := by
  have hh := scan_eq (a := l.map (bits f)) inj (by ext; simp [← eq])
    (empty_subset _) nd eq.le 0
  rw [bits_empty,eq,stats_eq] at hh
  unfold tie at ok
  simp only [hh,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with lt|ok
  · have strict : mean G < (p:ℚ)/q := by
      unfold mean
      rw [div_lt_div_iff₀ (by exact_mod_cast family_pos hs) (by exact_mod_cast pos),mul_comm]
      exact_mod_cast lt
    exact (ne_of_lt strict val).elim
  · obtain ⟨b,certified⟩ := certificate_of_search ok
    exact certificate_copy base count inj eq certified

end Extrema.Small
