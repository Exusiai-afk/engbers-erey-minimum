import Extrema.Masks
namespace Extrema.Small
open Finset
variable {V : Type} [DecidableEq V] {G P S : Graph V} {f : V → ℕ}
    {l : List (Finset V)} {i : ℕ} {x y z : V}

structure Seed (G P S : Graph V) (l : List (Finset V)) (f : V → ℕ) (i : ℕ) : Prop where
  sub : S ⊆ P
  size : S.card = i
  support : verts l.toFinset ⊆ verts S
  included : l.toFinset ⊆ G
  nodup : l.Nodup
  len : l.length + 1 = 2*i
  inj : Set.InjOn f (verts S)
  bounds : ∀ a ∈ verts S, f a < 2*i
  tree : l.map (bits f) ∈ trees i

theorem single (hp : Full G P) (h : ({x,y} : Finset V) ∈ P) (ne : x ≠ y) :
    Seed G P {{x,y}} [{x,y}] (fun a => if a = x then 0 else 1) 1 := by
  refine ⟨singleton_subset_iff.mpr h,by simp,by simp,by simpa using hp.sub h,by simp,
    by simp,?_,?_,?_⟩
  · intro a ha b hb
    simp [verts] at ha hb
    grind
  · intro a _
    split <;> decide
  · simp [bits_pair,ne.symm,trees]

def extend (f : V → ℕ) (y z : V) (i : ℕ) (a : V) : ℕ :=
  if a = y then 2*i else if a = z then 2*i+1 else f a

omit [DecidableEq V] in
theorem tree_cons (pos : 0 < i) (h : l.map (bits f) ∈ trees i) (b : f x < 2*i) :
    bitPair (f x) (2*i) :: bitPair (2*i) (2*i+1) :: l.map (bits f) ∈ trees (i+1) := by
  cases i with
  | zero => omega
  | succ i =>
    rw [trees,List.mem_flatMap]
    exact ⟨_,h,List.mem_map.mpr ⟨_,List.mem_range.mpr b,rfl⟩⟩

theorem Seed.grow (s : Seed G P S l f i) (pos : 0 < i)
    (hp : Full G P) (xs : x ∈ verts S) (eg : ({x,y} : Finset V) ∈ G)
    (bp : ({y,z} : Finset V) ∈ P) (out : ({y,z} : Finset V) ∉ S) (ne : y ≠ z) :
    Seed G P (insert {y,z} S) ({x,y} :: {y,z} :: l) (extend f y z i) (i+1) := by
  have yo := hp.mat.outside s.sub bp out (show y ∈ ({y,z} : Finset V) by simp)
  have zo := hp.mat.outside s.sub bp out (show z ∈ ({y,z} : Finset V) by simp)
  have old : ∀ a ∈ verts S, extend f y z i a = f a := by
    intro a ha
    simp [extend,show a ≠ y by grind,show a ≠ z by grind]
  have vs : verts (insert {y,z} S) = {y,z} ∪ verts S := by simp [verts]
  have diff : ({x,y} : Finset V) ≠ {y,z} := by
    intro eq
    have mem : x ∈ ({y,z} : Finset V) := by rw [← eq];simp
    simp at mem
    grind
  have absent : ∀ e ∈ l, y ∉ e := by
    intro e he hy
    exact yo (s.support (subverts (List.mem_toFinset.mpr he) hy))
  refine ⟨insert_subset bp s.sub,by rw [card_insert_of_notMem out,s.size],?_,?_,?_,?_,?_,?_,?_⟩
  · rw [vs,List.toFinset_cons,List.toFinset_cons]
    have sub := s.support
    unfold verts at *
    simp only [biUnion_insert,id_eq]
    intro a ha
    simp only [mem_union,mem_insert,mem_singleton] at *
    grind
  · simpa only [List.toFinset_cons] using
      insert_subset eg (insert_subset (hp.sub bp) s.included)
  · have a : ({x,y} : Finset V) ∉ l := fun h => absent _ h (by simp)
    have b : ({y,z} : Finset V) ∉ l := fun h => absent _ h (by simp)
    simp [a,b,diff,s.nodup]
  · have := s.len
    simp only [List.length_cons]; omega
  · rw [vs]
    intro a ha b hb
    change a ∈ ({y,z} : Finset V) ∪ verts S at ha
    change b ∈ ({y,z} : Finset V) ∪ verts S at hb
    simp only [mem_union,mem_insert,mem_singleton] at ha hb
    rcases ha with (rfl|rfl)|ha <;> rcases hb with (rfl|rfl)|hb
    all_goals try simp only [old _ ha]
    all_goals try simp only [old _ hb]
    all_goals try exact s.inj ha hb
    all_goals try have := s.bounds _ ha
    all_goals try have := s.bounds _ hb
    all_goals simp [extend,ne.symm] <;> omega
  · rw [vs]
    intro a ha
    simp only [mem_union,mem_insert,mem_singleton] at ha
    rcases ha with (rfl|rfl)|ha
    · simp [extend]
    · simp [extend,ne.symm]; omega
    · rw [old a ha]; have := s.bounds a ha; omega
  · have same : l.map (bits (extend f y z i)) = l.map (bits f) := by
      apply List.map_congr_left
      intro e he
      apply Nat.eq_of_testBit_eq
      intro j
      apply Bool.eq_iff_iff.mpr
      rw [hasBit,hasBit]
      exact exists_congr fun a => and_congr_right fun ha => by
        rw [old _ (s.support (subverts (List.mem_toFinset.mpr he) ha))]
    rw [List.map_cons,List.map_cons,same,bits_pair,bits_pair,old _ xs]
    simpa [extend,ne.symm] using tree_cons pos s.tree (s.bounds _ xs)

end Extrema.Small
