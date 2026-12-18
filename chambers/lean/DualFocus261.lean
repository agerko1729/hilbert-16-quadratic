import Oscillator261

/-! Transpose the last three linear recurrences in the eighth-degree
obstruction. The final scalar contraction then multiplies two
cubic expressions, reducing peak checking memory. -/
noncomputable section
namespace FourCycles.Focus.General

def dot (n : ℕ) (x y : Coeff) := ∑ i ∈ Finset.range (n+1), x i * y i

def dual (A : Quad) (n : ℕ) (v : Coeff) (i : ℕ) :=
  (n-i : ℕ) * A.u * v (i+2) +
  (i*A.p + (n-i : ℕ)*A.v) * v (i+1) +
  (i*A.q + (n-i : ℕ)*A.w) * v i + i*A.r * v (i-1)

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2000000 in
theorem dot_dual {n : ℕ} (ha : 5 ≤ n) (hb : n ≤ 7) (C : Quad) (x y : Coeff) :
    dot (n+1) x (coeff C n y) = dot n (dual C n x) y := by
  interval_cases n <;> norm_num [dot,Finset.sum_range_succ,coeff,dual] <;> ring

def row8 : Coeff
  | 0 | 8 => 35
  | 2 | 6 => 5
  | 4 => 3
  | _ => 0

theorem dot_mean (u : Coeff) : 128 * mean8 u = dot 8 row8 u := by
  norm_num [dot,Finset.sum_range_succ,row8,mean8]
  ring

def dual7 (x : Coeff) : Coeff
  | 0 => x 1+2*x 3+24*x 5/15+48*x 7/105
  | 1 => -15*x 0/105
  | 2 => x 3/3+4*x 5/15+8*x 7/105
  | 3 => -6*x 0/105-3*x 2/15
  | 4 => 3*x 5/15+6*x 7/105
  | 5 => -8*x 0/105-4*x 2/15-x 4/3
  | 6 => 15*x 7/105
  | 7 => -48*x 0/105-24*x 2/15-2*x 4-x 6
  | _ => 0

def dual6 (x : Coeff) : Coeff
  | 0 => 11*x 1/16+5*x 3/6+5*x 5/16
  | 1 => x 2/2+x 4/2+x 6/6
  | 2 => -x 1/16+x 3/6+x 5/16
  | 3 => x 4/4+x 6/12
  | 4 => -x 1/16-x 3/6+x 5/16
  | 5 => x 6/6
  | 6 => -5*x 1/16-5*x 3/6-11*x 5/16
  | _ => 0

theorem dot_seven (x y : Coeff) : dot 7 x (solve7 y) = dot 7 (dual7 x) y := by
  norm_num [dot,Finset.sum_range_succ,solve7,dual7]
  ring

theorem dot_six (x y : Coeff) : dot 6 x (solve6 y) = dot 6 (dual6 x) y := by
  norm_num [dot,Finset.sum_range_succ,solve6,dual6]
  ring

def row7 (C : Quad) := dual7 (dual C 7 row8)
def row6 (C : Quad) := dual6 (dual C 6 (row7 C))
def row5 (C : Quad) := dual C 5 (row6 C)

theorem contraction (C : Quad) : 128 * D8 C = dot 5 (row5 C) (J5 C) := by
  have h₇ := dot_dual (n:=7) (by decide) (by decide)
  have h₆ := dot_dual (n:=6) (by decide) (by decide)
  have h₅ := dot_dual (n:=5) (by decide) (by decide)
  rw [D8,dot_mean,h₇,J7,dot_seven,h₆,J6,dot_six,h₅]
  rfl

end FourCycles.Focus.General
