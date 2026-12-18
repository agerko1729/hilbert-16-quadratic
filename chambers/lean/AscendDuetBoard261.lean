import AscendDuetBox261
import AscendPressNorth261

/-! The oblique saddle cofactor gives an obstruction to
    simultaneous occupation even in the absence of any reference
    separatrix. It suffices to work along a single closed trajectory. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params Loop)
open Bautin (model)
open Bautin.Sky
open Bautin.Sky.Press (north)
variable {p : Params} {m : Plane} {s y : ℝ} (w : LargerSide p)

def gain (p : Params) (s : ℝ) := p.k*s-p.q/(1+2*p.q)
def share (p : Params) := (1+p.q)/(1+2*p.q)
def board (p : Params) (s : ℝ) (z : Plane) := s*z.2^2+(off p-z.1)*z.2-dip p

include w in
theorem north_facts : railA p (north p)=0 ∧ 0<gain p (north p) ∧ 0<north p := by
  have hq := w.left
  have hk : 0<p.k := sub_pos.mpr w.right
  have hv := Real.sq_sqrt w.contrast.le
  have hi : (1+4*p.k*p.C)*(1+2*p.q)^2=1+4*p.k*(1+2*p.q)^2*p.θ := by
    unfold Params.θ
    field_simp
    ring
  have hl := mul_neg_of_pos_of_neg (show 0<4*p.k*(1+2*p.q)^2 by positivity) w.theta
  have hs : (Real.sqrt (1+4*p.k*p.C)*(1+2*p.q))^2<1 := by
    rw [mul_pow,hv,hi];linarith only [hl]
  have ht : 0<gain p (north p) := by
    have ha : Real.sqrt (1+4*p.k*p.C)*(1+2*p.q)<1 := by nlinarith only [hs]
    unfold gain north
    field_simp
    rw [mul_comm p.k 4]
    linarith only [ha]
  refine ⟨?_,ht,pos_of_mul_pos_right ((div_pos hq (by positivity)).trans (sub_pos.mp ht)) hk.le⟩
  unfold railA north
  field_simp
  rw [show p.C*4*p.k=4*p.k*p.C by ring]
  nlinarith only [hv]

include w in
theorem cofactor (s : ℝ) (z : Plane) :
    (2*s*z.2+off p-z.1)*(p.field.eval z).2-z.2*(p.field.eval z).1=
    (share p*p.field.trace z-gain p s*z.2)*board p s z-z.2*res p s z.2 := by
  have ht := w.left
  have he : share p*p.field.trace z-gain p s*z.2 =
      (1+p.q)*z.1+(1-p.k*s)*z.2+(1-p.A+p.q*off p) := by
    rw [trace]
    simp [tr,model,off,share,gain]
    field_simp
    ring
  rw [he,evalu]
  have h₁ : dip p*(1+p.q)=g p := div_mul_cancel₀ _ (by positivity)
  have h₂ : off p*(1+2*p.q)=p.A-1 := div_mul_cancel₀ _ (by positivity)
  simp [vel,hom,model]
  unfold board res g Params.k
  unfold g at h₁
  linear_combination (z.1-off p-s*z.2)*h₁+dip p*h₂

include w in
theorem board_deriv (s : ℝ) (L : Loop p.field) (t : ℝ) :
    HasDerivAt (fun t => board p s (L.z t))
      ((share p*p.field.trace (L.z t)-gain p s*(L.z t).2)*board p s (L.z t)-(L.z t).2*res p s (L.z t).2) t := by
  rw [←cofactor w s]
  have h : HasDerivAt (fun t => (L.z t).2) (p.field.eval (L.z t)).2 t := (L.ode t).snd
  have hx : HasDerivAt (fun t => (L.z t).1) (p.field.eval (L.z t)).1 t := (L.ode t).fst
  apply ((((h.pow 2).const_mul s).add (((hasDerivAt_const t (off p)).sub hx).mul h)).sub_const (dip p)).congr_deriv
  simp;ring

theorem board_null (hy : 0<y) :
    board p s (p.xNull y,y)=s*y^2+off p*y+g p-dip p := by
  simp only [board,p.xNull_eq]
  unfold g Params.t
  field_simp;ring

include w in
theorem board_mark (hm : 0<m.2) (he : p.field.eval m=0)
    (hs : 0<s) (hr : ∀ y, m.2<y → p.R y<0) (hf : ∀y,0<y → 0≤res p s y) :
    0≤board p s m := by
  let H := fun y => s*y^2+off p*y+g p-dip p
  have he' : board p s m=H m.2 := by
    rw [show m=(p.xNull m.2,m.2) from Prod.ext (axis_zero w he).2.1 rfl,board_null hm]
  rw [he']
  by_contra! hn
  have hu : 0<g p-dip p := sub_pos.mpr (div_lt_self w.g_pos (by linarith only [w.left]))
  obtain ⟨b,h₁,h₂⟩ := exists_gt (max m.2 (-off p/s)) |>.imp fun b hb => max_lt_iff.mp hb
  have hv : 0<H b := by
    unfold H
    have h := mul_pos (show 0<s*b+off p by linarith only [(div_lt_iff₀ hs).mp h₂]) (hm.trans h₁)
    linarith only [h,hu]
  have hc : Continuous H := by unfold H;fun_prop
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc h₁.le hc.continuousOn ⟨hn.le,hv.le⟩
  have hy' := hy.1.lt_of_ne (fun e => hn.ne (e ▸ hz))
  have hy₀ := hm.trans hy'
  have ha := cofactor w s (p.xNull y,y)
  rw [board_null hy₀,show s*y^2+off p*y+g p-dip p=0 from hz,p.field_nullcline hy₀.ne'] at ha
  simp only [mul_zero,zero_sub] at ha
  linarith only [ha,mul_neg_of_pos_of_neg hy₀ (hr y hy'),mul_nonneg hy₀.le (hf y hy₀)]

end Chambers.Ascend.Duets
