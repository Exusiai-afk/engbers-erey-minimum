import Std

/-! Small orders. An edge is represented by the two set bits of its endpoints.
`scan` accumulates (number, sum of sizes) for maximal matchings. -/
namespace Extrema.Small

def bitPair (i j : Nat) : Nat := 2^i ||| 2^j

def scan (all : List Nat) : List Nat → Nat → Nat → Nat × Nat
  | [], s, n => if all.all (fun e => (e &&& s) != 0) then (1,n) else (0,0)
  | e :: l, s, n =>
    let a := scan all l s n
    if e &&& s = 0 then
      let b := scan all l (e ||| s) (n+1)
      (a.1+b.1, a.2+b.2)
    else a

def test (p q : Nat) (g : List Nat) : Bool :=
  let a := scan g g 0 0
  decide (q*a.2 ≤ p*a.1)

/-- Grow an ordered spanning tree containing a distinguished perfect matching. -/
def trees : Nat → List (List Nat)
  | 0 => []
  | 1 => [[bitPair 0 1]]
  | t+2 => (trees (t+1)).flatMap fun l =>
      (List.range (2*(t+1))).map fun i =>
        bitPair i (2*(t+1)) :: bitPair (2*(t+1)) (2*(t+1)+1) :: l

def edges (n : Nat) : List Nat :=
  (List.range n).flatMap fun j => (List.range j).map fun i => bitPair i j

/-- Try each subset only once, in list order. -/
def extras (accept : List Nat → Bool) : Nat → List Nat → List Nat → Bool
  | 0, _, g => accept g
  | _+1, [], _ => true
  | d+1, e :: l, g => extras accept d l (e :: g) && extras accept (d+1) l g

def allPass (t : Nat) (accept : List Nat → Bool) : Bool :=
  (trees t).all fun g =>
    extras accept 3 ((edges (2*t)).filter fun e => !g.contains e) g

def check (t p q : Nat) : Bool := allPass t (test p q)

end Extrema.Small
