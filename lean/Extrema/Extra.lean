import Extrema.ScanProof

namespace Extrema.Small
open Finset
variable {V : Type} [DecidableEq V] {G U : Graph V} {f : V → ℕ} {a : List ℕ}
    {l : List (Finset V)} {p q t : ℕ}

theorem bitPair_mem {x y n : ℕ} (a : x < n) (b : y < n) (ne : x ≠ y) :
    bitPair x y ∈ edges n := by
  rw [edges,List.mem_flatMap]
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨y,List.mem_range.mpr b,List.mem_map.mpr ⟨x,List.mem_range.mpr lt,rfl⟩⟩
  · exact ⟨x,List.mem_range.mpr a,List.mem_map.mpr ⟨y,List.mem_range.mpr lt,Nat.or_comm _ _⟩⟩

/-- At each step U contains exactly the unprocessed edges of the given graph.
The search need only follow the branch dictated by membership in U. -/
theorem extra_sound {accept : List ℕ → Bool} (inj : Set.InjOn f (verts G))
    (nd : l.Nodup) (eq : U ∪ l.toFinset = G) (dis : Disjoint U l.toFinset)
    (avail : ∀ e ∈ U, bits f e ∈ a)
    (ok : extras accept U.card a (l.map (bits f)) = true) :
    ∃ m : List (Finset V), m.Nodup ∧ m.toFinset = G ∧ accept (m.map (bits f)) = true := by
  induction a generalizing U l with
  | nil =>
    have u : U = ∅ := eq_empty_of_forall_notMem fun e he => by simpa using avail e he
    subst U
    exact ⟨l,nd,by simpa using eq,by simpa [extras] using ok⟩
  | cons z a ih =>
    by_cases non : U = ∅
    · subst U
      exact ⟨l,nd,by simpa using eq,by simpa [extras] using ok⟩
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr non))
    rw [hd,extras,Bool.and_eq_true] at ok
    by_cases has : ∃ e ∈ U, bits f e = z
    · obtain ⟨e,he,rfl⟩ := has
      have sub : U ⊆ G := eq ▸ subset_union_left
      refine ih (U := U.erase e) (l := e :: l) (List.nodup_cons.mpr
        ⟨by simpa using disjoint_left.mp dis he,nd⟩) ?_ ?_ ?_ ?_
      · rw [List.toFinset_cons,← eq]
        ext x
        simp only [mem_union,mem_erase,mem_insert]
        grind
      · rw [List.toFinset_cons,disjoint_insert_right]
        exact ⟨notMem_erase _ _,Disjoint.mono_left (erase_subset _ _) dis⟩
      · intro w hw
        obtain ⟨ne,m⟩ := mem_erase.mp hw
        exact (List.mem_cons.mp (avail w m)).resolve_left fun h =>
          ne (bits_inj inj (subverts (sub m)) (subverts (sub he)) h)
      · rw [card_erase_of_mem he,hd,Nat.succ_sub_one,List.map_cons]
        exact ok.1
    · apply ih nd eq dis
      · exact fun e he => (List.mem_cons.mp (avail e he)).resolve_left fun h => has ⟨_,he,h⟩
      · rw [hd]; exact ok.2

theorem tree_accept {accept : List ℕ → Bool} (h : Tri G (2*t)) (inj : Set.InjOn f (verts G))
    (bounds : ∀ x ∈ verts G, f x < 2*t)
    (nd : l.Nodup) (sub : l.toFinset ⊆ G) (size : l.length + 1 = 2*t)
    (tree : l.map (bits f) ∈ trees t) (ok : allPass t accept = true) :
    ∃ m : List (Finset V), m.Nodup ∧ m.toFinset = G ∧ accept (m.map (bits f)) = true := by
  have pass := List.all_eq_true.mp ok _ tree
  have cnt : (G \ l.toFinset).card = 3 := by
    rw [card_sdiff_of_subset sub,h.edges,List.toFinset_card_of_nodup nd]
    omega
  refine extra_sound inj nd (sdiff_union_of_subset sub) sdiff_disjoint
    (a := (edges (2*t)).filter fun e => !(l.map (bits f)).contains e) ?_ (by rwa [cnt])
  intro e he
  obtain ⟨eg,no⟩ := mem_sdiff.mp he
  apply List.mem_filter.mpr
  constructor
  · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (h.simple _ eg)
    have xs := subverts eg (show x ∈ ({x,y} : Finset V) by simp)
    have ys := subverts eg (show y ∈ ({x,y} : Finset V) by simp)
    rw [bits_pair]
    exact bitPair_mem (bounds _ xs) (bounds _ ys) (fun eq => ne (inj xs ys eq))
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff]
    rintro m'
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp m'
    have m := List.mem_toFinset.mpr hw
    exact no (bits_inj inj (subverts (sub m)) (subverts eg) eq ▸ m)

theorem tree_sound (h : Tri G (2*t)) (inj : Set.InjOn f (verts G))
    (bounds : ∀ x ∈ verts G, f x < 2*t)
    (nd : l.Nodup) (sub : l.toFinset ⊆ G) (size : l.length + 1 = 2*t)
    (tree : l.map (bits f) ∈ trees t) (pos : 0 < q) (ok : check t p q = true) :
    mean G ≤ (p:ℚ)/q := by
  obtain ⟨m,mn,eq,pass⟩ := tree_accept (accept:=test p q) h inj bounds nd sub size tree ok
  exact scan_sound h.simple inj mn eq pos pass

end Extrema.Small
