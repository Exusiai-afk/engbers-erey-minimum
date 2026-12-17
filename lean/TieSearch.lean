import SmallSearch

/-! Only ties require an isomorphism witness. The pruning heuristic need
not be complete for soundness. A failed search rejects the entire check. -/
namespace Extrema.Small
abbrev Pattern := List (Nat × Nat)

def mapAt (l : List Nat) (i : Nat) := (l[i]?).getD 0

def fits (h : Pattern) (g l : List Nat) : Bool :=
  h.all fun e => e.1 >= l.length || e.2 >= l.length ||
    g.contains (bitPair (mapAt l e.1) (mapAt l e.2))

def certificate (n : Nat) (h : Pattern) (g l : List Nat) : Bool :=
  decide (((List.range n).map (mapAt l)).Nodup) &&
  h.all fun e => g.contains (bitPair (mapAt l e.1) (mapAt l e.2))

def tryLabels (n : Nat) (h : Pattern) (g : List Nat) : Nat → List Nat → Bool
  | 0, l => certificate n h g l
  | fuel+1, l => (List.range n).any fun i =>
    !(l.contains i) && fits h g (l ++ [i]) && tryLabels n h g fuel (l ++ [i])

def tie (n p q : Nat) (h : Pattern) (g : List Nat) : Bool :=
  let a := scan g g 0 0
  decide (q*a.2 < p*a.1) || tryLabels n h g n []

def allTies (t p q : Nat) (h : Pattern) : Bool :=
  allPass t (tie (2*t) p q h)

def model4 : Pattern := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def model6 : Pattern := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(1,4),(0,3)]
def model8 : Pattern := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),(1,4),(0,5)]
def model10 : Pattern := [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,8),(8,9),(9,4),
  (3,4),(4,7)]

end Extrema.Small
