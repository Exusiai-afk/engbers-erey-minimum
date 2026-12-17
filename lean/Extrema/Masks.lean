import Extrema.Scan

namespace Extrema.Small
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V} {f : V → ℕ} {S T : Finset V}

noncomputable def bits (f : V → ℕ) (s : Finset V) : ℕ :=
  s.toList.foldr (fun x z => 2^(f x) ||| z) 0

omit [DecidableEq V] in
theorem hasBit (i : ℕ) :
    (bits f S).testBit i = true ↔ ∃ x ∈ S, f x = i := by
  have aux (l : List V) :
      (l.foldr (fun x z => 2^(f x) ||| z) 0 : ℕ).testBit i = true ↔ ∃ x ∈ l, f x = i := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
        decide_eq_true_eq,ih,List.mem_cons]
      grind
  simpa [bits] using aux S.toList

omit [DecidableEq V] in
@[simp] theorem bits_empty : bits f ∅ = 0 := by simp [bits]

theorem bits_union : bits f (S ∪ T) = bits f S ||| bits f T := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or,Bool.or_eq_true,hasBit,mem_union]
  grind

@[simp] theorem bits_pair (x y : V) :
    bits f {x,y} = bitPair (f x) (f y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [hasBit,bitPair,Nat.testBit_two_pow]

theorem bits_inj (inj : Set.InjOn f (verts G)) (s : S ⊆ verts G) (t : T ⊆ verts G)
    (eq : bits f S = bits f T) : S = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hyx⟩ := hasBit (f := f) (S := T) (f x) |>.mp
      (eq ▸ (hasBit (f := f) _).mpr ⟨_,hx,rfl⟩)
    exact inj (t hy) (s hx) hyx ▸ hy
  · intro hx
    obtain ⟨y,hy,hyx⟩ := hasBit (f := f) (S := S) (f x) |>.mp
      (eq.symm ▸ (hasBit (f := f) _).mpr ⟨_,hx,rfl⟩)
    exact inj (s hy) (t hx) hyx ▸ hy

theorem bits_disjoint (inj : Set.InjOn f (verts G)) (s : S ⊆ verts G) (t : T ⊆ verts G) :
    bits f S &&& bits f T = 0 ↔ Disjoint S T := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro x hx hy
    have hh := congrArg (fun a : ℕ => a.testBit (f x)) h
    simp [(hasBit (f := f) _).mpr ⟨_,hx,rfl⟩,(hasBit (f := f) _).mpr ⟨_,hy,rfl⟩] at hh
  · intro d
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and,Bool.and_eq_true,hasBit,Nat.zero_testBit,Bool.false_eq_true,iff_false]
    rintro ⟨⟨x,hx,ex⟩,y,hy,ey⟩
    exact disjoint_left.mp d hx (inj (t hy) (s hx) (ey.trans ex.symm) ▸ hy)

theorem subverts {e : Finset V} (h : e ∈ G) : e ⊆ verts G :=
  fun _ hx => mem_verts.mpr ⟨e,h,hx⟩

end Extrema.Small
