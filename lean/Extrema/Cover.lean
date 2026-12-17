import Extrema.GrowTree
import Extrema.Extra

namespace Extrema.Small
open Finset
variable {V : Type} [DecidableEq V] {G P : Graph V} {t i p q : ℕ}

theorem grow_all (h : Tri G (2*t)) (hp : Full G P) (pc : P.card = t)
    (pos : 1 ≤ i) (le : i ≤ t) :
    ∃ S l f, Seed G P S l f i := by
  induction i, pos using Nat.le_induction with
  | base =>
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (h.simple e (hp.sub he))
    exact ⟨_,_,_,single hp he ne⟩
  | succ i pos ih =>
    obtain ⟨S,l,f,s⟩ := ih (by omega)
    have ne : S.Nonempty := card_pos.mp (s.size.symm ▸ pos)
    have less : S ≠ P := by
      intro eq
      have := s.size
      rw [eq,pc] at this
      omega
    obtain ⟨e,he⟩ := frontier_nonempty h.simple h.connected hp s.sub ne less
    obtain ⟨B,hb,m⟩ := mem_biUnion.mp he
    obtain ⟨bp,out⟩ := mem_sdiff.mp hb
    obtain ⟨eg,x,xs,y,yb,rfl⟩ := mem_filter.mp m
    obtain ⟨z,yz,rfl⟩ := h.simple.pair (hp.sub bp) yb
    exact ⟨_,_,_,s.grow pos hp xs eg bp out yz⟩

/-- A graph with no perfect matching is bounded without enumeration.
Otherwise a spanning tree through a perfect matching leaves exactly three
extra edges. The test uses an arbitrary injective labelling of the vertices
constructed along that tree, without any isomorphism oracle. -/
theorem check_sound (h : Tri G (2*t)) (ht : 1 ≤ t) (pos : 0 < q)
    (lo : (t:ℚ) - 1 ≤ (p:ℚ)/q) (ok : check t p q = true) : mean G ≤ (p:ℚ)/q := by
  by_cases someP : (level G t).Nonempty
  · obtain ⟨P,pl⟩ := someP
    have hp := full_of_level h.simple h.order pl
    have pc := (mem_level.mp pl).2
    obtain ⟨S,l,f,s⟩ := grow_all h hp pc ht le_rfl
    have eq : S = P := eq_of_subset_of_card_le s.sub (by rw [pc,s.size])
    subst S
    exact tree_sound h (fun _ hx _ hy => s.inj (hp.cover hx) (hp.cover hy))
      (fun x hx => s.bounds x (hp.cover hx)) s.nodup s.included s.len s.tree pos ok
  · have te := total_even h.simple h.order
    rw [not_nonempty_iff_eq_empty.mp someP,card_empty,Nat.add_zero] at te
    apply le_trans _ lo
    apply (div_le_iff₀ (by exact_mod_cast family_pos h.simple : (0:ℚ) < (family G).card)).mpr
    rw [← Nat.cast_one,← Nat.cast_sub ht]
    exact_mod_cast te

end Extrema.Small
