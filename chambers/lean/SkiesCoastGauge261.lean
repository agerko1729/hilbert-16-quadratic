import SkiesCoastHorizon261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wind
open Chambers.Affine Trine Chart
open Chambers.Skies.Median.Coast.Arc (P Q σ sig_sq mix)
variable {w:Data} {f:Coeff} (h:Wind w f) (g:Arc w)
def gauge (x:Plane):=Real.log x.2+Real.exp (σ h.dir*(x.1/x.2))/h.j
def score (r t:ℝ):=σ h.dir*(r+t^2)*(1-Real.exp (σ h.dir*r))+
    Real.exp (σ h.dir*r)/h.j*((hom w.f (r,1) t).1-r*(r+t^2))
theorem pressure (hw:w.Roots) {r:ℝ} (hr:poly w r≤0):h.score r 0<0:=by
  have hd:(hom w.f (r,1) 0).1-r*(r+0^2)=poly w r:=by
    simp [hom,hw.k_id,hw.shear,area_eq hw,poly];ring
  rw [score,hd,zero_pow (by decide:2≠0),add_zero]
  have hu:=div_pos (Real.exp_pos (σ h.dir*r)) h.pos
  rcases lt_trichotomy (σ h.dir*r) 0 with hp|hp|hp
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hp (sub_pos.mpr (Real.exp_lt_one_iff.mpr hp)))
      (mul_nonpos_of_nonneg_of_nonpos hu.le hr)
  · have hh:σ h.dir≠0:=by cases h.dir <;>norm_num [σ]
    have hz:poly w r<0:=by rw [(mul_eq_zero.mp hp).resolve_left hh];simpa [poly] using area_pos hw
    rw [hp,zero_mul,zero_add];exact mul_neg_of_pos_of_neg (by simpa only [hp] using hu) hz
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hp (sub_neg.mpr (Real.one_lt_exp_iff.mpr hp)))
    (mul_nonpos_of_nonneg_of_nonpos hu.le hr)
theorem tall:∀ᶠ y in atTop,∀x,(x,y)∈g.cup→h.score (x/y) (1/y)<0:=by
  let z:Space:=((g.limit false,g.limit true),0)
  have ht:∀ᶠ v in 𝓝 z,∀u∈Icc (0:ℝ) 1,h.score (mix v.1.1 v.1.2 u) v.2<0:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hc:Continuous (fun v:Space×ℝ=>h.score (mix v.1.1.1 v.1.1.2 v.2) v.1.2):=by
      unfold score mix hom;fun_prop
    exact hc.continuousAt.eventually_lt_const (h.pressure g.h (g.interval hu))
  have hv:Tendsto (fun y=>((g.wing false y/y,g.wing true y/y),1/y)) atTop (𝓝 z):=by
    simpa only [one_div] using ((g.infinity false).prodMk_nhds (g.infinity true)).prodMk_nhds tendsto_inv_atTop_zero
  filter_upwards [hv.eventually ht] with y hy x hx
  have ha:g.wing false y<x:=by simpa [Arc.D,σ] using hx.2 false
  have hb:x<g.wing true y:=by simpa [Arc.D,σ] using hx.2 true
  have hh:=sub_pos.mpr (ha.trans hb)
  let u:=(x-g.wing false y)/(g.wing true y-g.wing false y)
  have hu:u∈Icc (0:ℝ) 1:=⟨(div_pos (sub_pos.mpr ha) hh).le,
    ((div_lt_one hh).mpr (sub_lt_sub_right hb _)).le⟩
  have h₀:0<y:=g.toe_pos.trans hx.1
  rw [show x/y=mix (g.wing false y/y) (g.wing true y/y) u by unfold mix u;field_simp;ring]
  exact hy u hu
theorem rate (v:Run f) {t:ℝ} (ht:0<(v.a t).2):HasDerivAt (h.gauge ∘v.a)
    (v.u t*(v.a t).2*h.score ((v.a t).1/(v.a t).2) (1/(v.a t).2)) t:=by
  let x:=v.a t
  have hx:x.2≠0:=ht.ne'
  have hp:(hom w.f (x.1/x.2,1) (1/x.2)).1=P w x/x.2^2:=by
    unfold P vel hom;dsimp;field_simp
  have hd:=v.dy h t
  apply ((hd.log ht.ne').fun_add (((((v.dx h t).div hd ht.ne').const_mul (σ h.dir)).exp).div_const h.j)).congr_deriv
  unfold score
  change _=v.u t*x.2*(σ h.dir*(x.1/x.2+(1/x.2)^2)*(1-Real.exp (σ h.dir*(x.1/x.2)))+
    Real.exp (σ h.dir*(x.1/x.2))/h.j*((hom w.f (x.1/x.2,1) (1/x.2)).1-x.1/x.2*(x.1/x.2+(1/x.2)^2)))
  rw [hp]
  have he:=h.pos.ne'
  dsimp only [x,Pi.div_apply,Q] at *
  cases h.dir <;>simp only [σ,Bool.false_eq_true,ite_true,ite_false] <;>field_simp <;> ring
end Chambers.Skies.Median.Coast.Wind