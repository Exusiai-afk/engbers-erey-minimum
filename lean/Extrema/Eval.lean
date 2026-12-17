import Extrema.Insert

namespace Extrema
open Finset
variable {V : Type} [DecidableEq V]

/-- Certified branch-and-reduce enumeration. The recursion never visits
arbitrary subsets of the ambient vertex type. -/
def enumF : ℕ → List (Finset V) → Finset (Graph V)
  | 0, _ => {∅}
  | _+1, [] => {∅}
  | n+1, e :: l =>
    ((enumF n l).filter fun M => ∃ f ∈ M, ∃ x ∈ e, x ∈ f) ∪
      (enumF n (l.filter (fun f => decide (Disjoint f e)))).image (insert e)

theorem enumF_ok (n : ℕ) (l : List (Finset V)) (len : l.length ≤ n)
    (nd : l.Nodup) (hs : Simple l.toFinset) : family l.toFinset = enumF n l := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    ext M
    simp [enumF,Maximal,Matching]
    grind
  | succ n ih =>
    cases l with
    | nil =>
      ext M
      simp [enumF,Maximal,Matching]
      grind
    | cons e l =>
      rw [List.toFinset_cons] at hs ⊢
      obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
      simp only [List.length_cons, Nat.succ_le_succ_iff] at len
      have tail : Simple l.toFinset := fun f hf => hs f (mem_insert_of_mem hf)
      have ne : e.Nonempty := card_pos.mp (by rw [hs _ (mem_insert_self _ _)];decide)
      have sub : (l.filter fun f => decide (Disjoint f e)).toFinset = cut l.toFinset e := by
        ext f; simp [cut]
      have h := ih (l.filter fun f => decide (Disjoint f e))
        ((List.length_filter_le _ _).trans len) (nd.filter _)
        (by rw [sub];exact fun f hf => tail f (mem_filter.mp hf).1)
      rw [sub] at h
      rw [adjoin ne (by simpa using no),enumF,h,missFam,ih l len nd tail]

def counts (l : List (Finset V)) :=
  let f := enumF l.length l
  (f.card, ∑ M ∈ f, M.card)

theorem cert {l : List (Finset V)} (nd : l.Nodup) (hs : Simple l.toFinset)
    {c s : ℕ} (h : counts l = (c,s)) : (family l.toFinset).card = c ∧ total l.toFinset = s := by
  unfold total
  rw [enumF_ok _ _ le_rfl nd hs]
  exact Prod.mk.inj h

end Extrema
