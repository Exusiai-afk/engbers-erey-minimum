import Extrema.Eval
import Extrema.Building

namespace Extrema
open Finset

def four : List (Finset ℕ) := [{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]
def five : List (Finset ℕ) := [{1,2},{2,3},{3,4},{4,1},{0,1},{0,2},{0,3}]
def six : List (Finset ℕ) := [{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},{1,4},{0,3}]
def eight : List (Finset ℕ) := [{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,7},{7,0},{1,4},{0,5}]
def ten : List (Finset ℕ) := [{0,1},{1,2},{2,3},{3,0},{4,5},{5,6},{6,7},{7,8},{8,9},{9,4},
  {3,4},{4,7}]
def twelve : List (Finset ℕ) :=
  [{0,1},{1,2},{2,3},{3,0},{4,5},{5,6},{6,7},{7,4},
   {8,9},{9,10},{10,11},{11,8},{0,4},{0,8}]

def dropHub (l : List (Finset ℕ)) := l.filter fun f => decide (Disjoint f {0})

theorem certifyData {n c s d r : ℕ} {l : List (Finset ℕ)}
    (b : Base l.toFinset n) (nd : l.Nodup)
    (all : counts l = (c,s)) (rest : counts (dropHub l) = (d,r)) :
    Data l.toFinset n c s d r := by
  have eq : (dropHub l).toFinset = cut l.toFinset {0} := by ext; simp [dropHub,cut]
  have hs : Simple (dropHub l).toFinset := by
    rw [eq]
    exact fun f hf => b.simple f (mem_filter.mp hf).1
  have h := cert (nd.filter _) hs rest
  unfold dropHub at eq
  rw [eq] at h
  have a := cert nd b.simple all
  exact ⟨b,a.1,a.2,h.1,h.2⟩

set_option maxHeartbeats 6000000

theorem four_base : Base four.toFinset 4 := by
  constructor
  · unfold Simple; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Back; decide +kernel

theorem four_counts : (family four.toFinset).card = 3 ∧ total four.toFinset = 6 :=
  cert (by decide +kernel) four_base.simple (by decide +kernel)

theorem five_base : Base five.toFinset 5 := by
  constructor
  · unfold Simple; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Back; decide +kernel

theorem five_data : Data five.toFinset 5 8 16 2 4 :=
  certifyData five_base (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem six_base : Base six.toFinset 6 := by
  constructor
  · unfold Simple; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Back; decide +kernel

theorem six_counts : (family six.toFinset).card = 6 ∧ total six.toFinset = 16 :=
  cert (by decide +kernel) six_base.simple (by decide +kernel)

theorem eight_base : Base eight.toFinset 8 := by
  constructor
  · unfold Simple; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Back; decide +kernel

theorem eight_counts : (family eight.toFinset).card = 11 ∧ total eight.toFinset = 38 :=
  cert (by decide +kernel) eight_base.simple (by decide +kernel)

theorem ten_base : Base ten.toFinset 10 := by
  constructor
  · unfold Simple; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Back; decide +kernel

theorem ten_counts : (family ten.toFinset).card = 16 ∧ total ten.toFinset = 70 :=
  cert (by decide +kernel) ten_base.simple (by decide +kernel)

theorem twelve_base : Base twelve.toFinset 12 := by
  constructor
  · unfold Simple; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Back; decide +kernel

theorem twelve_data : Data twelve.toFinset 12 24 128 8 40 :=
  certifyData twelve_base (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Extrema
