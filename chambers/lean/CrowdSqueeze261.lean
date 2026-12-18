import CrowdChannel261
import CrowdLower261

/-! Fixed-height rescaling of the nullcline velocity.
The secant bounds the adverse cubic term when the
lone reciprocal root is sufficiently close to zero. -/
open Set Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {w : Binest.Data} {p : Plane} {s r : ℝ}

def fresh (w : Binest.Data) (q : ℝ) := {w with q:=q}
def shrink (r : ℝ) (p : Plane) : Plane := (r*raised p-p.2⁻¹,p.2)
theorem shrink_inv (hr : r≠0) (p : Plane) : shrink r⁻¹ (shrink r p)=p := by
  ext <;> simp [shrink,raised,hr]
theorem shrink_cont (h : Roots w) (t : ℝ) : ContinuousOn (shrink t) (J w) := by
  intro p hp
  have hn := (h.high hp).ne'
  unfold shrink raised;fun_prop
def Roots.squeeze (h : Roots w) (hr : r≠0) : Channel w where
  send := shrink r
  back := shrink r⁻¹
  fw := fun _ hp=>hp
  bw := fun _ hp=>hp
  left := fun p _=>shrink_inv hr p
  right := fun p _=>by simpa using shrink_inv (inv_ne_zero hr) p
  forward := shrink_cont h r
  backward := shrink_cont h r⁻¹
  base := by ext <;> simp [shrink,raised,Binest.Data.a,Chart.pt]

def shrinkD (r : ℝ) (p v : Plane) : Plane := (r*v.1+(1-r)*v.2/p.2^2,v.2)
theorem shrink_d (r : ℝ) {x : ℝ→Plane} {t : ℝ} {v : Plane} (hd : HasDerivAt x v t) (hn : (x t).2≠0) :
    HasDerivAt (shrink r ∘ x) (shrinkD r (x t) v) t := by
  have h₁ : HasDerivAt (fun t=>(x t).1) v.1 t := hd.fst
  have h₂ : HasDerivAt (fun t=>(x t).2) v.2 t := hd.snd
  have h₃ := h₂.fun_inv hn
  refine ((((h₁.fun_add h₃).const_mul r).fun_sub h₃).prodMk h₂).congr_deriv ?_
  ext <;> simp [shrinkD];ring

def reserve (w : Binest.Data) (r : ℝ) (p : Plane) :=
  (1+w.B*p.2)*(w.q*r*(w.A+w.X-w.Y+w.B-2*p.2⁻¹)+p.2⁻¹-w.B)+w.q*r*(1+r)*raised p
theorem Roots.reserve_nonneg (h : Roots w) (hr : 0<r) (hk : r≤1) (ht : w.B≤w.q*r*w.A)
    (hp : p∈J w) (he : 0≤cut w p) : 0≤reserve w r p := by
  have hy := h.high hp
  have hv := h.interval hp
  have hz : 0≤raised p+(1+w.B*p.2)*(w.X-p.2⁻¹) := by
    rw [show raised p+(1+w.B*p.2)*(w.X-p.2⁻¹)=cut w p by unfold raised cut;field_simp;ring]
    exact he
  have hu := mul_pos h.lo hr
  have hh : 0≤w.q*r*(w.A+w.X-w.Y+w.B-2*p.2⁻¹)+p.2⁻¹-w.B-w.q*r*(1+r)*(w.X-p.2⁻¹) := by
    linarith only [ht,hv.1,mul_pos hu h.B,mul_pos hu (sub_pos.mpr h.xy),
      mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hk)) (sub_pos.mpr hv.2).le]
  unfold reserve
  linarith only [mul_nonneg (add_pos zero_lt_one (mul_pos h.B hy)).le hh,
    mul_nonneg (mul_pos hu (add_pos zero_lt_one hr)).le hz]

theorem shrink_wedge (w : Binest.Data) (p : Plane) (hy : p.2≠0) (hr : r≠0) (s : ℝ) :
    wedge (vel (C w) p) (shrinkD r⁻¹ (shrink r p) (s • vel (C (fresh w (w.q*r^2))) (shrink r p)))=
      s*p.2*(raised p)^2*(1-r)*reserve w r p := by
  rw [motion _ _ hy,motion _ (shrink r p) hy]
  simp only [shrinkD,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,wedge,shrink,
    show ∀a b:ℝ,raised (a,b)=a+b⁻¹ from fun _ _=>rfl,sub_add_cancel]
  unfold reserve raised H freq R fresh Binest.Data.D Binest.Data.P
  field_simp
  ring

theorem Roots.permit_q (h : Roots w) {K : Set Plane} (hc : Binest.Circle (C w) w.a K)
    (hr : 0<r) (hk : r≤1) (ht : w.B≤w.q*r*w.A) :
    (h.squeeze hr.ne').permits (fresh w (w.q*r^2)) K := by
  let u := fresh w (w.q*r^2)
  intro x v hv hx hd
  let D := fun t=>shrinkD r⁻¹ (x t) (v t • vel (C u) (x t))
  refine ⟨D,?_⟩
  intro t ht' hh
  have hn := (h.high ht').ne'
  have hct := (hd t).continuousAt
  have hvt := hv.continuousAt (x:=t)
  have hc' : ContinuousAt D t := by
    have hn' := pow_ne_zero 2 hn
    unfold D shrinkD vel hom;fun_prop
  refine ⟨shrink_d _ (hd t) hn,hc',?_⟩
  let p := (h.squeeze hr.ne').back (x t)
  have hp := (h.squeeze hr.ne').bw ht'
  have he : shrink r p=x t := (h.squeeze hr.ne').right _ ht'
  change 0≤wedge (vel (C w) p) (shrinkD r⁻¹ (x t) (v t • vel (C (fresh w (w.q*r^2))) (x t)))
  rw [←he,shrink_wedge w p (h.high hp).ne' hr.ne']
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_pos (hx t) (h.high hp)).le (sq_nonneg _))
    (sub_nonneg.mpr hk)) (h.reserve_nonneg hr hk ht hp (h.cut_disk hc hh))
end Chambers.Fence.Crowd
