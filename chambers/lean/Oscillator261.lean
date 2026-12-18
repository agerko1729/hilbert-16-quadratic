import FourCycles.FocusJets
import FourCycles.LyapOrder

/-! The pinned FocusJets recurrence for all quadratic oscillators.
Both quadratic rows are arbitrary, including the horizontal-square
coefficient in the second row. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace FourCycles.Focus.General

structure Quad where
  p : ℝ
  q : ℝ
  r : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

def wave (A : Quad) (z : Plane) : Plane :=
  (A.p*z.1^2+A.q*z.1*z.2+A.r*z.2^2,A.u*z.1^2+A.v*z.1*z.2+A.w*z.2^2)

def coeff (A : Quad) (n : ℕ) (c : Coeff) (i : ℕ) :=
  (if 2 ≤ i then (n+2-i : ℕ)*A.u*c (i-2) else 0) +
  (if i = 0 then 0 else ((i-1 : ℕ)*A.p+(n+1-i : ℕ)*A.v)*c (i-1)) +
  (if i ≤ n then (i*A.q+(n-i : ℕ)*A.w)*c i else 0) +
  (if i < n then (i+1 : ℕ)*A.r*c (i+1) else 0)

set_option maxRecDepth 6144 in
set_option maxHeartbeats 4000000 in
theorem force (A : Quad) (n : ℕ) (hn : n ≤ 7) (c : Coeff) (z : Plane) :
    dir n c z (wave A z) = hom (n+1) (coeff A n c) z := by
  interval_cases n <;> norm_num [dir,hom,coeff,wave,Finset.sum_range_succ] <;> ring

structure Form (A : Quad) (n : ℕ) (c : Coeff) (d : ℝ) where
  E : ℝ → Plane → ℝ
  K : ℝ × ℝ → ℝ
  k0 : K (0,1) = 1
  contK : Continuous K
  ends : ∀ r x, E r (x,0) - E r (1,0) = (x-1)*K (r,x)
  rate : ∀ (v r : ℝ) {z : ℝ → Plane} {t : ℝ},
    HasDerivAt z (v • (rot (z t) + r • wave A (z t))) t →
    HasDerivAt (fun s => E r (z s))
      (v*r^(n-2) * (d*sq (z t)^(n/2) + r*dir n c (z t) (wave A (z t)))) t

def F2 (A : Quad) : Form A 2 c2 0 where
  E _ := hom 2 c2
  K w := divdiff 2 c2 w.2
  k0 := by norm_num [divdiff,c2,Finset.sum_range_succ]
  contK := by unfold divdiff; fun_prop
  ends _ x := endpoints 2 c2 x
  rate v r _ _ h := by
    have hd := derivative 2 c2 h
    rw [linear] at hd
    have he (z : Plane) : dir 2 c2 z (rot z) = 0 := by
      norm_num [dir,c2,rot,Finset.sum_range_succ]
      ring
    simpa [he] using hd

def Form.next {A : Quad} {n : ℕ} {c g : Coeff} {u d : ℝ} (J : Form A n c u)
    (hn : 2 ≤ n) (h0 : u = 0)
    (he : ∀ z, dir n c z (wave A z) + dir (n+1) g z (rot z) = d*sq z^((n+1)/2)) :
    Form A (n+1) g d where
  E r z := J.E r z + r^(n-1) * hom (n+1) g z
  K w := J.K w + w.1^(n-1) * divdiff (n+1) g w.2
  k0 := by simp [J.k0,show n-1 ≠ 0 by omega]
  contK := by apply J.contK.add; unfold divdiff; fun_prop
  ends r x := by linear_combination J.ends r x + r^(n-1)*endpoints (n+1) g x
  rate v r z t hz := by
    have hd := (J.rate v r hz).fun_add ((derivative (n+1) g hz).const_mul (r^(n-1)))
    rw [linear] at hd
    convert! hd using 1
    rw [←he,h0,show n+1-2=n-1 by omega,show n-1=(n-2)+1 by omega,pow_succ]
    ring

def J3 (A : Quad) := solve3 (coeff A 2 c2)

def F3 (A : Quad) : Form A 3 (J3 A) 0 :=
  (F2 A).next (by decide) rfl fun z => by
    rw [force A 2 (by decide)]
    exact solve3_eq (coeff A 2 c2) z

def J4 (A : Quad) := solve4 (coeff A 3 (J3 A))
def D4 (A : Quad) := mean4 (coeff A 3 (J3 A))

def F4 (A : Quad) : Form A 4 (J4 A) (D4 A) :=
  (F3 A).next (by decide) rfl fun z => by
    rw [force A 3 (by decide)]
    exact solve4_eq (coeff A 3 (J3 A)) z

def J5 (A : Quad) := solve5 (coeff A 4 (J4 A))

def F5 (A : Quad) (h4 : D4 A = 0) : Form A 5 (J5 A) 0 :=
  (F4 A).next (by decide) h4 fun z => by
    rw [force A 4 (by decide)]
    exact solve5_eq (coeff A 4 (J4 A)) z

def J6 (A : Quad) := solve6 (coeff A 5 (J5 A))
def D6 (A : Quad) := mean6 (coeff A 5 (J5 A))

def F6 (A : Quad) (h4 : D4 A = 0) : Form A 6 (J6 A) (D6 A) :=
  (F5 A h4).next (by decide) rfl fun z => by
    rw [force A 5 (by decide)]
    exact solve6_eq (coeff A 5 (J5 A)) z

def J7 (A : Quad) := solve7 (coeff A 6 (J6 A))

def F7 (A : Quad) (h4 : D4 A = 0) (h6 : D6 A = 0) : Form A 7 (J7 A) 0 :=
  (F6 A h4).next (by decide) h6 fun z => by
    rw [force A 6 (by decide)]
    exact solve7_eq (coeff A 6 (J6 A)) z

def J8 (A : Quad) := solve8 (coeff A 7 (J7 A))
def D8 (A : Quad) := mean8 (coeff A 7 (J7 A))

def F8 (A : Quad) (h4 : D4 A = 0) (h6 : D6 A = 0) : Form A 8 (J8 A) (D8 A) :=
  (F7 A h4 h6).next (by decide) rfl fun z => by
    rw [force A 7 (by decide)]
    exact solve8_eq (coeff A 7 (J7 A)) z


theorem D4_formula (A : Quad) :
    D4 A = (A.q*(A.p+A.r)-A.v*(A.u+A.w)-2*A.p*A.u+2*A.r*A.w)/8 := by
  norm_num [D4,mean4,coeff,J3,solve3,c2]
  ring

end FourCycles.Focus.General
