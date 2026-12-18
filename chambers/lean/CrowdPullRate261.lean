import CrowdShadow261

/-! Inward comparison for differentiable paths in a nonlinear
pullback. Only the reference field must be quadratic. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
variable (B : Face) {f : Coeff} {K : Set Plane} (h : Guard f K)
variable {x v : ℝ→Plane} {t : ℝ}

def rayGap (p : Plane) := B.X p-B.radius h (B.u p)
def angularSpeed (p v : Plane) := (B.Y v-B.u p*B.X v)/B.X p
def clockSpeed (f : Coeff) (p v : Plane) := angularSpeed B p v / B.angular f (B.X p) (B.u p)
def reference (p v : Plane) :=
  let r := B.u p
  clockSpeed B f p v * (Polar.A (B.F f) r+(B.X p+B.radius h r)*Polar.P (B.F f) r-B.slopeAt h r*Polar.H (B.F f) r)

theorem gap_d (hd : HasDerivAt x (v t) t) (hp : 0<B.X (x t)) (hs : 0<spin f (B.boundary h (B.u (x t)))) :
    HasDerivAt (rayGap B h ∘ x) (B.X (v t)-B.slopeAt h (B.u (x t))*angularSpeed B (x t) (v t)) t := by
  have he := B.act_d hd
  have hx : HasDerivAt (B.X ∘ x) (B.X (v t)) t := he.fst
  have hy : HasDerivAt (B.Y ∘ x) (B.Y (v t)) t := he.snd
  have hr : HasDerivAt (B.u ∘ x) (angularSpeed B (x t) (v t)) t := by
    refine (hy.div hx hp.ne').congr_deriv ?_
    simp only [angularSpeed,comp_apply,Face.u]
    field_simp
  have hh := hx.sub ((B.rim_d h hs).comp t hr)
  exact hh

theorem speed_le (hf : Rotor f) {p v : Plane} (hp : 0<B.X p) (hs : 0<B.angular f (B.X p) (B.u p))
    (hw : 0≤wedge (vel f p) v) :
    B.X v ≤ clockSpeed B f p v*(B.X p*B.growth f (B.X p) (B.u p)) := by
  have hh := mul_nonneg B.posN.le hw
  rw [←act_wedge,←B.speed,B.view hp.ne',Polar.polar (B.base hf)] at hh
  rw [clockSpeed,div_mul_eq_mul_div,le_div_iff₀ hs,angularSpeed,←mul_assoc,div_mul_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ hp
  unfold Face.angular Face.growth Polar.rate Polar.K Polar.H
  unfold wedge at hh
  unfold Face.X Face.Y at *
  linarith only [hh]

theorem control (hd : HasDerivAt x (v t) t) (hp : 0<B.X (x t))
    (hs : 0<spin f (B.boundary h (B.u (x t)))) (hv : 0<B.angular f (B.X (x t)) (B.u (x t)))
    (hw : 0≤wedge (vel f (x t)) (v t)) :
    ∃d,HasDerivAt (rayGap B h ∘ x) d t ∧ d≤reference B h (x t) (v t)*rayGap B h (x t) := by
  let a := B.X (x t)
  let r := B.u (x t)
  let R := B.radius h r
  let C := clockSpeed B f (x t) (v t)
  have hh : B.X (v t) ≤ C*(a*B.growth f a r) := speed_le B h.toRotor hp hv hw
  have he : angularSpeed B (x t) (v t)=C*B.angular f a r := (div_mul_cancel₀ _ hv.ne').symm
  have hr : B.slopeAt h r*B.angular f R r=R*B.growth f R r :=
    div_mul_cancel₀ _ (B.positive h.toRotor _ _ hs).ne'
  refine ⟨_,gap_d B h hd hp hs,?_⟩
  rw [he]
  apply le_trans (sub_le_sub_right hh _)
  apply le_of_eq
  change C*(a*B.growth f a r)-B.slopeAt h r*(C*B.angular f a r)=
    C*(Polar.A (B.F f) r+(a+R)*Polar.P (B.F f) r-B.slopeAt h r*Polar.H (B.F f) r)*(a-R)
  unfold Face.growth Face.angular Polar.rate at hr ⊢
  linear_combination -C*hr

theorem reference_cont (hx : ContinuousAt x t) (hv : ContinuousAt v t) (hp : 0<B.X (x t))
    (hs : 0<spin f (B.boundary h (B.u (x t)))) (ha : 0<B.angular f (B.X (x t)) (B.u (x t))) :
    ContinuousAt (fun t=>reference B h (x t) (v t)) t := by
  have hu := (B.cont_u hp.ne').comp hx
  have hR := (B.continuous_radius h).continuousAt.comp hu
  have hS := (B.slope_cont h hs).comp (f:=B.u ∘ x) hu
  have hX : ContinuousAt (B.X ∘ x) t := B.cont_x.continuousAt.comp hx
  have hx' : ContinuousAt (B.X ∘ v) t := B.cont_x.continuousAt.comp hv
  have hy' : ContinuousAt (B.Y ∘ v) t := (show Continuous B.Y by unfold Face.Y act;fun_prop).continuousAt.comp hv
  have hP : Continuous (Polar.P (B.F f)) := by unfold Polar.P;fun_prop
  have hH : Continuous (Polar.H (B.F f)) := by unfold Polar.H Polar.P Polar.Q;fun_prop
  have hA : Continuous (Polar.A (B.F f)) := by unfold Polar.A;fun_prop
  have hK : Continuous (Polar.K (B.F f)) := by unfold Polar.K Polar.A Polar.B;fun_prop
  have htr := hH.continuousAt.comp hu
  have hrate : ContinuousAt (fun t => B.angular f (B.X (x t)) (B.u (x t))) t :=
    (hK.continuousAt.comp hu).add (hX.mul htr)
  have hw := ((hy'.sub (hu.mul hx')).div hX hp.ne').div hrate ha.ne'
  exact hw.mul (((hA.continuousAt.comp hu).add ((hX.add hR).mul (hP.continuousAt.comp hu))).sub (hS.mul htr))
end Chambers.Fence.Crowd
