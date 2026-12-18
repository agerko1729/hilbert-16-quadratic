import CoveSaddle261

/-! The two transformed branches lie in the strip
    of strict variational pressure. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane} (c:Link b) (h:Chart b)
include h
theorem mono_P (hy:1≤z):ChamberAffineSmall.P b.1 1≤ChamberAffineSmall.P b.1 z:=by
  have hp:=h.1.1.1
  have ht:=hp.trans h.1.tall
  change 1^2*(D b+1)/(1+b.1)≤z^2*(D b+z)/(z+b.1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh:0≤(z-1)*((D b+1)*(z*(1+b.1)+b.1)+z^2*(1+b.1)):=by positivity
  linarith only [hh]
theorem drives (t:ℝ) (ht:1≤height c t):0<left b (c.z t):=by
  have hx:=xsmall c h t
  have hy:=sub_pos.mpr hx
  have he:=end_side c h
  have hh:=h.aux hx
  have hn:=h.aux he.1
  rw [he.2.1,one_mul] at hn
  have hm:1-coordX b (c.z t)≤a b*coordY b (c.z t):=
    (le_mul_of_one_le_left hy.le ht).trans_eq hh
  have hlt:coordX b (top c)<coordX b (c.z t):=by
    by_contra! hk
    have hu:coordY b (top c)≤coordY b (c.z t):=
      le_of_mul_le_mul_left (by linarith only [hn,hm,hk]) h.ap
    have hv:=mul_le_mul_of_nonneg_left hu h.rp.le
    have hb: (c.z t).2 < (top c).2:=(below c t).2
    rw [h.whereY (c.z t),h.whereY (top c)] at hb
    exact hb.not_ge (sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith only [hv,hk]) h.pp.le) _)
  have hg:G b (top c)<G b (c.z t):=div_lt_div_of_pos_left h.kp hy (sub_lt_sub_left hlt 1)
  rw [he.2.2] at hg
  unfold left ChamberAffineMotion.X
  have hp:=mono_P h (show 1≤Z b (c.z t) from ht)
  linarith only [hp,hg]
theorem rates (t:ℝ):HasDerivAt (height c) (scale b (c.z t)*left b (c.z t)) t ∧
    HasDerivAt (pulse c) (scale b (c.z t)*right b (c.z t)) t:=
  h.motion (c.ode _) (xsmall c h _) (below c _).1
theorem ends {l:Filter ℝ} (he:Tendsto c.z l (𝓝 (top c))):
    Tendsto (height c) l (𝓝 1) ∧ Tendsto (pulse c) l (𝓝 (K b-ChamberAffineSmall.P b.1 1)):=by
  have hh:=end_side c h
  have hx:Continuous (coordX b):=by unfold coordX U V;fun_prop
  have hy:Continuous (coordY b):=by unfold coordY U V;fun_prop
  have hz:ContinuousAt (Z b) (top c):=(continuousAt_const.mul hy.continuousAt).div
    (continuousAt_const.sub hx.continuousAt) (sub_pos.mpr hh.1).ne'
  have hv:ContinuousAt (G b) (top c):=continuousAt_const.div
    (continuousAt_const.sub hx.continuousAt) (sub_pos.mpr hh.1).ne'
  exact ⟨hh.2.1 ▸ hz.tendsto.comp he,hh.2.2 ▸ hv.tendsto.comp he⟩
theorem positive_scale (t:ℝ):0<scale b (c.z t):=h.scaled (xsmall c h _) (below c _).1
theorem positive_pulse (t:ℝ):0<pulse c t:=div_pos h.kp (sub_pos.mpr (xsmall c h _))
theorem side (t:ℝ):height c t∈Ioo (-b.1) 1:=by
  refine ⟨h.travel (xsmall c h _) (below c _).1,?_⟩
  by_contra! hn
  have he (s:ℝ) (hs:1≤height c s):0<deriv (height c) s:=by
    rw [(rates c h s).1.deriv];exact mul_pos (positive_scale c h _) (drives c h s hs)
  have ho (s u:ℝ) (hs:1≤height c s) (hu:s<u):height c s<height c u:=by
    have hd (w:ℝ):HasDerivAt (fun w:ℝ=>height c w-height c s) (deriv (height c) w) w:=
      (rates c h w).1.differentiableAt.hasDerivAt.sub_const _
    apply sub_pos.mp
    apply Excursion.upcross hu (fun w _=>(hd w).differentiableAt) _ (le_of_eq (sub_self _).symm)
    intro w _ hw
    rw [(hd w).deriv]
    exact he w (hs.trans_eq (sub_eq_zero.mp hw).symm)
  have hk:=hn.trans_lt (ho t (t+1) hn (lt_add_one _))
  exact hk.not_ge (ge_of_tendsto (ends c h (later c)).1
    ((eventually_gt_atTop (t+1)).mono fun s hs=>(ho _ _ hk.le hs).le))
end Chambers.Sct.Jump.Shoal.Cove
