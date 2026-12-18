import AscendDuetDrift261

/-! Translate the oblique graph by a constant to gain
    a strict quadratic residual on the opposite side. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky
variable {p : Params} {m : Plane} {s d y : ℝ} (w : LargerSide p)
def shifted (p : Params) (s d : ℝ) (z : Plane) := board p s z-d*z.2
def cost (p : Params) (s d y : ℝ) := y*res p s y+d*(g p+p.q*dip p)-
  d*y*(share p*(1-p.A)+p.q*(off p-d))-d*y^2*(share p-gain p s+p.q*s)

include w in
theorem rate (s d : ℝ) (z : Plane) :
    (2*s*z.2+off p-d-z.1)*(p.field.eval z).2-z.2*(p.field.eval z).1=
    (share p*p.field.trace z-gain p s*z.2-p.q*d)*shifted p s d z-cost p s d z.2 := by
  have ht := w.left
  have he : share p*p.field.trace z=(1+p.q)*z.1+share p*(1-p.A+z.2) := by
    simp [share,Field.trace,Poly.dx,Poly.dy,Params.field]
    field_simp;ring
  have hy : (p.field.eval z).2=z.1*z.2+g p := by rw [Params.field_eval];rfl
  have hh := cofactor w s z
  rw [he,hy] at hh ⊢
  unfold shifted board cost
  unfold board at hh
  linear_combination hh

include w in
theorem shifted_deriv (s d : ℝ) (L : Loop p.field) (t : ℝ) :
    HasDerivAt (fun t=>shifted p s d (L.z t))
      ((share p*p.field.trace (L.z t)-gain p s*(L.z t).2-p.q*d)*shifted p s d (L.z t)-cost p s d (L.z t).2) t := by
  rw [←rate w s d]
  have hb := board_deriv w s L t
  rw [←cofactor w s] at hb
  have hh : HasDerivAt (fun z=>(L.z z).2) (p.field.eval (L.z t)).2 t := (L.ode t).snd
  apply (hb.fun_sub (hh.const_mul d)).congr_deriv
  ring

theorem shifted_null (hy : 0<y) :
    shifted p s d (p.xNull y,y)=s*y^2+(off p-d)*y+g p-dip p := by
  simp only [shifted,board,p.xNull_eq]
  unfold g Params.t
  field_simp;ring

include w in
theorem shifted_mark (hm : 0<m.2) (he : p.field.eval m=0)
    (hs : 0<s) (hr : ∀ y, m.2<y → p.R y<0) (hf : ∀y,0<y → 0≤cost p s d y) :
    0≤shifted p s d m := by
  let H := fun y => s*y^2+(off p-d)*y+g p-dip p
  have he' : shifted p s d m=H m.2 := by
    rw [show m=(p.xNull m.2,m.2) from Prod.ext (axis_zero w he).2.1 rfl,shifted_null hm]
  rw [he']
  by_contra! hn
  have hu : 0<g p-dip p := sub_pos.mpr (div_lt_self w.g_pos (by linarith only [w.left]))
  obtain ⟨b,h₁,h₂⟩ := exists_gt (max m.2 (-(off p-d)/s)) |>.imp fun b hb => max_lt_iff.mp hb
  have hv : 0<H b := by
    unfold H
    have h := mul_pos (show 0<s*b+(off p-d) by linarith only [(div_lt_iff₀ hs).mp h₂]) (hm.trans h₁)
    linarith only [h,hu]
  have hc : Continuous H := by unfold H;fun_prop
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc h₁.le hc.continuousOn ⟨hn.le,hv.le⟩
  have hy' := hy.1.lt_of_ne (fun e => hn.ne (e ▸ hz))
  have hy₀ := hm.trans hy'
  have ha := rate w s d (p.xNull y,y)
  rw [shifted_null hy₀,show s*y^2+(off p-d)*y+g p-dip p=0 from hz,p.field_nullcline hy₀.ne'] at ha
  simp only [mul_zero,zero_sub] at ha
  linarith only [ha,mul_neg_of_pos_of_neg hy₀ (hr y hy'),hf y hy₀]

include w in
theorem shifted_exponent (L : Loop p.field) (hy : ∀t,0<(L.z t).2)
    (hs : 0<gain p s) (hd' : 0<d) (hf : ∀y,0<y → 0≤cost p s d y) {a : ℝ} (ha : 0<shifted p s d (L.z a)) :
    0<divergenceIntegral L := by
  have hq := w.left
  have hp : 0<share p := by unfold share;positivity
  let tr : ℝ → ℝ := fun t => p.field.trace (L.z t)
  have hc : Continuous tr := by
    have := L.continuous
    unfold tr Field.trace Poly.dx Poly.dy
    fun_prop
  let W t := Real.exp (-share p * ∫x in a..t,tr x)
  have hd (t) : HasDerivAt W (W t * (-share p*tr t)) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul (-share p)).exp
  let F t := W t*shifted p s d (L.z t)
  let D t := -W t*((gain p s*(L.z t).2+p.q*d)*shifted p s d (L.z t)+cost p s d (L.z t).2)
  have hw (t) : 0<W t := Real.exp_pos _
  have hk (t) : HasDerivAt F (D t) t := by
    apply ((hd t).mul (shifted_deriv w s d L t)).congr_deriv
    unfold D tr;ring
  have hv (t) (ht : 0<F t) : D t<0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (hw t))
      (add_pos_of_pos_of_nonneg (mul_pos (add_pos (mul_pos hs (hy t)) (mul_pos hq hd')) (pos_of_mul_pos_right ht (hw t).le)) (hf _ (hy t)))
  have he : F (a+L.T)=W (a+L.T)*shifted p s d (L.z a) := by unfold F;rw [L.per]
  have hh := falls hk hv (lt_add_of_pos_right a L.pos) (he.symm ▸ mul_pos (hw _) ha)
  rw [he] at hh
  have hm := (mul_lt_mul_iff_left₀ ha).mp hh
  have hper : Function.Periodic tr L.T := fun t => congrArg p.field.trace (L.per t)
  have hu := hper.intervalIntegral_add_eq 0 a
  simp only [zero_add] at hu
  unfold W at hm
  rw [Real.exp_lt_exp,intervalIntegral.integral_same,mul_zero,←hu] at hm
  exact pos_of_mul_neg_right hm (neg_nonpos.mpr hp.le)

include w in
theorem shifted_excludes {G : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (hG : G⊆upperHalfPlane) (hm : Surrounds G m) (hr : ReturnAt p.field G P r)
    (hy : 0<m.2) (he : p.field.eval m=0) (ht : ∀ y,m.2<y → p.R y<0)
    (hs : 0<gain p s) (hd' : 0<d) (hf : ∀y,0<y → 0≤cost p s d y) : 1<deriv P r := by
  have hq := w.left
  have hs' : 0<s := pos_of_mul_pos_right ((div_pos hq (by positivity)).trans
    (sub_pos.mp hs)) (sub_nonneg.mpr w.right.le)
  have ha := shifted_mark w hy he hs' ht hf
  obtain ⟨a,h₀,_,h₁⟩ := launches hr.periodic hm
  obtain ⟨L,e,_,hh⟩ := ChamberFlightConvergence.return_loop hr
  obtain ⟨t,hb⟩ : launch m (a false)∈range L.z := e.symm ▸ h₁ false
  have hv : 0<shifted p s d (L.z t) := by
    rw [hb,show shifted p s d (launch m (a false))=shifted p s d m-a false*m.2 by simp [shifted,board,launch];ring]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos h₀ hy).trans_le ha)
  rw [hh,←Real.exp_zero,Real.exp_lt_exp]
  exact shifted_exponent w L (fun t => hG (e ▸ mem_range_self t)) hs hd' hf hv

end Chambers.Ascend.Duets
