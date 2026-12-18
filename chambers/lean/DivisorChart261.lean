import DivisorGauge261

/-! Stereographic coordinates on the closed upper hemisphere.
The polynomial vector field in these coordinates has a positive
time factor everywhere, including the equator. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Divisor.Chart
open Chambers.Affine
variable {f : Coeff} {q : Space} {a u : Plane} {t : ℝ} {z : ℝ → Space}

def pt (q : Space) := (1+q.2)⁻¹ • q.1
def R (a : Plane) := 1+Affine.sq a
def W (a : Plane) := 1-Affine.sq a
def m (a : Plane) : Space := ((2:ℝ) • a,W a)
def H (f : Coeff) (a : Plane) := hom f (m a).1 (m a).2
def L (f : Coeff) (a : Plane) := Collar.dot a (H f a)
def K (f : Coeff) (a : Plane) := R a • H f a - (2*L f a) • a
def D (a u : Plane) : Space := ((2:ℝ) • u,-(2*Collar.dot a u))
def DK (f : Coeff) (a u : Plane) :=
  let v := Lyap.homD f (m a) (D a u)
  (2*Collar.dot a u) • H f a + R a • v -
    (2*(Collar.dot u (H f a)+Collar.dot a v)) • a - (2*L f a) • u

theorem rpos (a : Plane) : 0 < R a := by unfold R Affine.sq; positivity
theorem cont (h : 0 ≤ q.2) : ContinuousAt pt q := by
  have hn : 1+q.2 ≠ 0 := by positivity
  unfold pt
  fun_prop

theorem coords (h : q ∈ disk) : R (pt q) = 2/(1+q.2) ∧ m (pt q) = R (pt q) • q := by
  have hn : 1+q.2 ≠ 0 := by linarith [h.2]
  have hh : R (pt q) = 2/(1+q.2) := by
    simp only [R,pt,Affine.sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
    linear_combination h.1
  refine ⟨hh,?_⟩
  rw [m,hh]
  apply Prod.ext
  · simp [pt,smul_smul,div_eq_mul_inv]
  change 1-Affine.sq (pt q) = (2/(1+q.2))*q.2
  rw [show 1-Affine.sq (pt q)=2-R (pt q) by unfold R; ring,hh]
  field_simp; ring

theorem odef (h : q ∈ disk) : (2*R (pt q)^2)⁻¹ • K f (pt q) =
    (1+q.2)⁻¹ • (compact f q).1 - ((compact f q).2/(1+q.2)^2) • q.1 := by
  obtain ⟨hr,hm⟩ := coords h
  have he : H f (pt q) = R (pt q)^2 • hom f q.1 q.2 := by
    rw [H,hm]
    ext <;> simp [hom] <;> ring
  have hn : 1+q.2 ≠ 0 := by linarith [h.2]
  rw [K,L,he,hr]
  ext <;> simp only [pt,compact,radial,Collar.dot,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp <;> ring

theorem ode (h : Trajectory f z) (t : ℝ) :
    HasDerivAt (pt ∘ z) ((2*R (pt (z t))^2)⁻¹ • K f (pt (z t))) t := by
  have hn : 1+(z t).2 ≠ 0 := by linarith [(h.mem t).2]
  rw [odef (h.mem t)]
  have hw := ((Lyap.Wrate (h.ode t)).const_add 1).inv hn
  have hp := (h.ode t).hasFDerivAt.fst.hasDerivAt
  convert! hw.smul hp using 1
  ext <;> simp <;> ring

theorem smoothm : ContDiff ℝ 1 m := by unfold m W Affine.sq; fun_prop
theorem smoothK (f : Coeff) : ContDiff ℝ 1 (K f) := by
  unfold K R L H m W Collar.dot Affine.sq hom; fun_prop

theorem mrate {p : ℝ → Plane} (h : HasDerivAt p u t) :
    HasDerivAt (m ∘ p) (D (p t) u) t := by
  convert! (h.const_smul (2:ℝ)).prodMk ((Sense.rrule h).const_sub 1) using 1

theorem Krate {p : ℝ → Plane} (h : HasDerivAt p u t) :
    HasDerivAt (K f ∘ p) (DK f (p t) u) t := by
  let v := Lyap.homD f (m (p t)) (D (p t) u)
  have hh : HasDerivAt (H f ∘ p) v t := Lyap.hom_rate f (mrate h)
  have ha := Sense.rrule h
  have hx := (h.hasFDerivAt.fst.hasDerivAt).mul (hh.hasFDerivAt.fst.hasDerivAt)
  have hy := (h.hasFDerivAt.snd.hasDerivAt).mul (hh.hasFDerivAt.snd.hasDerivAt)
  have hl : HasDerivAt (L f ∘ p) (Collar.dot u (H f (p t))+Collar.dot (p t) v) t :=
    (hx.add hy).congr_deriv (by simp [Collar.dot]; ring)
  have hr := ((ha.const_add 1).smul hh).sub ((hl.const_mul 2).smul h)
  exact hr.congr_deriv (by simp only [Function.comp_apply,DK,R,v]; abel)

theorem divergence (f : Coeff) (a : Plane) :
    (DK f a (1,0)).1+(DK f a (0,1)).2 = 2*R a*Dulac.tau f (m a)-8*L f a := by
  simp [DK,D,L,H,hom,Lyap.homD,Dulac.tau,m,R,W,Affine.sq,Collar.dot]
  ring

theorem radial_rate (a : Plane) : Collar.dot a (K f a) = W a * L f a := by
  simp [K,L,W,R,Affine.sq,Collar.dot]
  ring

theorem project (a : Plane) : D a (K f a) =
    (2*R a) • (H f a,0) - (2*L f a) • m a := by
  unfold D
  rw [radial_rate]
  ext <;> simp [K,m] <;> ring

end Chambers.Divisor.Chart
