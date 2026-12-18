import BautinRail261

/-! The measured slope on a rising flight. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {m y : ℝ}

def tangent (y : ℝ) := ((u.path y).1-off p+dip p/y)/y

theorem place (hy : 0<y) : u.path y=(rail p (u.tangent y) y,y) := by
  refine Prod.ext ?_ (u.path_y hy)
  change (u.path y).1=rail p (u.tangent y) y
  unfold rail tangent
  rw [div_mul_cancel₀ _ hy.ne']
  ring

theorem normal_pos (hy : 0<y) : 0<(vel (model p) (rail p (u.tangent y) y,y)).2 := by
  rw [←u.place hy,path,u.normal]
  exact u.positive _

theorem slope_rate (hy : 0<y) :
    HasDerivAt u.tangent (res p (u.tangent y) y/(y*(vel (model p) (rail p (u.tangent y) y,y)).2)) y := by
  have hx : HasDerivAt (fun r => (u.path r).1)
      ((u.v (u.time y))⁻¹*(vel (model p) (u.path y)).1) y := by
    rw [←model_eq];exact (u.path_rate hy).fst
  have h₁ : (vel (model p) (u.path y)).2=u.v (u.time y) := u.normal _
  have he := hasDerivAt_id' y
  have hd := ((hx.sub_const (off p)).fun_add ((hasDerivAt_const y (dip p)).div he hy.ne')).div he hy.ne'
  apply hd.congr_deriv
  rw [←residual u.good hy,←u.place hy,h₁]
  have hn := (u.positive (u.time y)).ne'
  unfold tangent
  dsimp
  field_simp;ring

theorem end_high : Tendsto u.tangent atTop (𝓝 (slope u.b)) := by
  have hv := u.ratio.comp u.centers.2
  have hx : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have he := (hv.sub (hx.const_mul (off p))).add ((hx.pow 2).const_mul (dip p))
  simp only [zero_pow two_ne_zero,mul_zero,sub_zero,add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [comp_apply,(u.clock ht).2]
  change u.x (u.time t)/t-off p*t⁻¹+dip p*(t⁻¹)^2=(u.x (u.time t)-off p+dip p/t)/t
  ring

theorem end_low (hm : res p m 0=0) : Tendsto u.tangent (𝓝[>] 0) (𝓝 m) := by
  have he : 0<g p+2*p.q*dip p := by
    have := u.good.force;have := u.good.positive
    unfold dip;positivity
  have hd (x : ℝ) : res p x 0=(m-x)*(g p+2*p.q*dip p) := by
    unfold res at hm ⊢
    linarith only [hm]
  have hv (x k : ℝ) (h : 0<k*(m-x)) : ∀ᶠ y in 𝓝[>] 0,0<k*(u.tangent y-x) := by
    have hh := u.order x k (by rw [hd,←mul_assoc];exact mul_pos h he)
    filter_upwards [self_mem_nhdsWithin,u.centers.1.eventually hh] with y hy hh
    rw [(u.clock hy).2] at hh
    change 0<k*((u.path y).1-rail p x y) at hh
    rw [u.place hy] at hh
    apply (mul_pos_iff_of_pos_right hy).mp
    unfold rail at hh
    linarith only [hh]
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
  · filter_upwards [hv x 1 (by linarith)] with y hy;linarith
  filter_upwards [hv x (-1) (by linarith)] with y hy;linarith
end Chambers.Bautin.Sky.Flight
