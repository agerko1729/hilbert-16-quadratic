import SctCutPower261

/-! Weighted divergence with one strict, affine
    denominator and a possibly vanishing numerator. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Angle (along)
open Affine (perp)
open Dulac (V)
variable (P : Base) (e : ℝ) (w : Plane)

def v := (e*w.1+P.mass,e*w.2+P.d)
def R (p : Plane) := along w (hom P.W p 0)-along w p*along w (perp p)
def force (p : Plane) := (-cut e (V w p)/V (v P e w) p) • vel P.W p

theorem homogeneous (t : ℝ) (p : Plane) : R P w (t • p)=t^2*R P w p := by
  simp [R,along,perp,hom];ring

theorem residual (p : Plane) : along w (vel P.W p)=along w (perp p)*V w p+R P w p := by
  simp [R,along,perp,V,vel,hom,Base.W,SecWeak.S];ring

theorem overhead (p : Plane) :
    tr P.W p+e*along w (perp p)=along (v P e w) (perp p) := by
  simp [v,along,perp,Base.W,Base.mass,SecWeak.S,tr];ring

theorem smoothV : ContDiff ℝ 1 (V w) := by unfold V along;fun_prop
theorem derivV (p u : Plane) : fderiv ℝ (V w) p u=along w u := by
  have hd := ((smoothV w).differentiable one_ne_zero p).hasFDerivAt
  have hr := Flux.ray_deriv p u 0
  exact (hd.comp_hasDerivAt_of_eq 0 hr (by simp [Flux.ray])).unique ((Angle.d_along w hr).const_add 1)

variable {P e w} {p : Plane}
theorem smooth (he : 1<e) (hv : V (v P e w) p≠0) : ContDiffAt ℝ 1 (force P e w) p := by
  have h : ContDiff ℝ 1 (vel P.W) := by unfold vel hom;fun_prop
  exact ((((cut_smooth he).comp (smoothV w)).neg.contDiffAt.div (smoothV _).contDiffAt hv)).smul h.contDiffAt

theorem rate (he : 1<e) (hv : V (v P e w) p≠0) (u : Plane) :
    fderiv ℝ (force P e w) p u =
    (-cut e (V w p)/V (v P e w) p) • Lyap.homD P.W (p,1) (u,0) +
    ((cut e (V w p)*along (v P e w) u-e*cut (e-1) (V w p)*along w u*V (v P e w) p) /
       V (v P e w) p^2) • vel P.W p := by
  let z := Flux.ray p u
  have hp : z 0=p := by simp [z,Flux.ray]
  have hz : HasDerivAt z u 0 := Flux.ray_deriv _ _ _
  have hq (w : Plane) : HasDerivAt (V w ∘ z) (along w u) 0 := (Angle.d_along w hz).const_add 1
  have hd := ((smooth he hv).differentiableAt one_ne_zero).hasFDerivAt
  have hm := ((cut_deriv he _).comp 0 (hq w)).neg.div (hq (v P e w)) (show V _ (z 0)≠0 by rwa [hp])
  have hve : HasDerivAt (vel P.W ∘ z) (Lyap.homD P.W (p,1) (u,0)) 0 := by
    have h := Lyap.hom_rate P.W (hz.prodMk (hasDerivAt_const 0 (1:ℝ)))
    change HasDerivAt (vel P.W ∘ z) (Lyap.homD P.W (z 0,1) (u,0)) 0 at h
    rwa [hp] at h
  have hh := (hd.comp_hasDerivAt_of_eq 0 hz hp.symm).unique (hm.smul hve)
  simp only [Pi.neg_apply,Pi.div_apply,comp_apply,hp] at hh
  rw [hh];congr 2;ring

theorem divergence (he : 1<e) (hv : V (v P e w) p≠0) :
    Flux.div (force P e w) p = cut e (V w p)*R P (v P e w) p/V (v P e w) p^2 -
        e*cut (e-1) (V w p)*R P w p/V (v P e w) p := by
  let u:=v P e w
  have h : Flux.div (force P e w) p = -cut e (V w p)/V u p*tr P.W p+
    (cut e (V w p)*along u (vel P.W p)-e*cut (e-1) (V w p)*along w (vel P.W p)*V u p)/V u p^2 := by
    rw [Flux.div,Flux.trace,rate he hv,rate he hv]
    simp only [u,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add,Lyap.homD,along,tr]
    ring
  rw [h,residual,residual,←cut_id he,show tr P.W p=along u (perp p)-e*along w (perp p) from eq_sub_of_add_eq (overhead ..)]
  unfold u;field_simp;ring

end Chambers.Sct.Cut
