import Extrema.TieChecks
import Extrema.TieProof
import Extrema.Cover

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V} {t p q : ℕ}

namespace Small

theorem all_ties_sound {d : Pattern} (base : Base (decode d) (2*t)) (h : Tri G (2*t))
    (ht : 1 ≤ t) (pos : 0 < q) (lo : (t:ℚ) - 1 < (p:ℚ)/q)
    (ok : allTies t p q d = true) (val : mean G = (p:ℚ)/q) : CopyOf G (decode d) := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < (verts G).card by rw [h.order];omega)
  letI : Nonempty V := ⟨x⟩
  have someP : (level G t).Nonempty := by
    by_contra no
    have te := total_even h.simple h.order
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,Nat.add_zero] at te
    have le : mean G ≤ (t:ℚ)-1 := by
      apply (div_le_iff₀ (by exact_mod_cast family_pos h.simple : (0:ℚ) < (family G).card)).mpr
      rw [← Nat.cast_one,← Nat.cast_sub ht]
      exact_mod_cast te
    exact (not_lt.mpr le) (by rwa [val])
  obtain ⟨P,pl⟩ := someP
  have hp := full_of_level h.simple h.order pl
  have pc := (mem_level.mp pl).2
  obtain ⟨S,l,f,s⟩ := grow_all h hp pc ht le_rfl
  have eq : S = P := eq_of_subset_of_card_le s.sub (by rw [pc,s.size])
  subst S
  have inj : Set.InjOn f (verts G) := fun _ hx _ hy => s.inj (hp.cover hx) (hp.cover hy)
  obtain ⟨m,nd,eq,pass⟩ := tree_accept (accept:=tie (2*t) p q d) h inj
    (fun x hx => s.bounds x (hp.cover hx)) s.nodup s.included s.len s.tree ok
  exact tie_sound base h.edges h.simple inj nd eq pos val pass

end Small
open Small

theorem four_iff (h : Tri G 4) : mean G = 2 ↔ CopyOf G four.toFinset := by
  have eq : decode model4 = four.toFinset := by decide +kernel
  have b : Base (decode model4) 4 := by rw [eq]; exact four_base
  constructor
  · intro val
    rw [← eq]
    exact all_ties_sound (t:=2) (p:=2) (q:=1) b h (by decide) (by decide) (by norm_num)
      ties4 (by norm_num at val ⊢; exact val)
  · intro iso
    rw [iso.mean_eq,mean,four_counts.1,four_counts.2]
    norm_num

theorem six_iff (h : Tri G 6) : mean G = 8/3 ↔ CopyOf G six.toFinset := by
  have eq : decode model6 = six.toFinset := by decide +kernel
  have b : Base (decode model6) 6 := by rw [eq]; exact six_base
  constructor
  · intro val
    rw [← eq]
    exact all_ties_sound (t:=3) (p:=8) (q:=3) b h (by decide) (by decide) (by norm_num)
      ties6 (by norm_num at val ⊢; exact val)
  · intro iso
    rw [iso.mean_eq,mean,six_counts.1,six_counts.2]
    norm_num

theorem eight_iff (h : Tri G 8) : mean G = 38/11 ↔ CopyOf G eight.toFinset := by
  have eq : decode model8 = eight.toFinset := by decide +kernel
  have b : Base (decode model8) 8 := by rw [eq]; exact eight_base
  constructor
  · intro val
    rw [← eq]
    exact all_ties_sound (t:=4) (p:=38) (q:=11) b h (by decide) (by decide) (by norm_num)
      ties8 (by norm_num at val ⊢; exact val)
  · intro iso
    rw [iso.mean_eq,mean,eight_counts.1,eight_counts.2]
    norm_num

theorem ten_iff (h : Tri G 10) : mean G = 35/8 ↔ CopyOf G ten.toFinset := by
  have eq : decode model10 = ten.toFinset := by decide +kernel
  have b : Base (decode model10) 10 := by rw [eq]; exact ten_base
  constructor
  · intro val
    rw [← eq]
    exact all_ties_sound (t:=5) (p:=35) (q:=8) b h (by decide) (by decide) (by norm_num)
      ties10 (by norm_num at val ⊢; exact val)
  · intro iso
    rw [iso.mean_eq,mean,ten_counts.1,ten_counts.2]
    norm_num

end Extrema
