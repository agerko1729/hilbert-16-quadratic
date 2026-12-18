import Sweep261

/-! Radial comparison for a differentiable curve of arbitrary
speed and a polynomial guard. The inward turn need only hold
along the curve while it is in the guard. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Face
open Chambers.Affine
variable (B : Face) {g : Coeff} {K : Set Plane} {s t : ℝ}
  {q : ℝ → Plane} {v : Plane}

def coeffT (g : Coeff) (r x y : ℝ) :=
  let f := B.F g
  ((Polar.A f r+(x+y)*Polar.P f r)*Polar.K f r+x*y*Polar.P f r*Polar.H f r)/
    (B.angular g x r*B.angular g y r)

theorem tan_diff {x y r : ℝ} (hx : B.angular g x r ≠ 0) (hy : B.angular g y r ≠ 0) :
    B.tangent g r x-B.tangent g r y = B.coeffT g r x y*(x-y) := by
  unfold tangent coeffT;dsimp only
  field_simp
  unfold growth angular Polar.rate;ring

theorem coeffT_cont {x y r : ℝ → ℝ} (hx : ContinuousAt x t) (hy : ContinuousAt y t)
    (hr : ContinuousAt r t) (ha : B.angular g (x t) (r t) ≠ 0) (hb : B.angular g (y t) (r t) ≠ 0) :
    ContinuousAt (fun t => B.coeffT g (r t) (x t) (y t)) t := by
  have hn := mul_ne_zero ha hb
  unfold coeffT angular Polar.rate Polar.K Polar.H Polar.A Polar.P Polar.B Polar.Q
  fun_prop (disch := exact hn)

def slopeSpeed (p v : Plane) := (B.Y v-B.u p*B.X v)/B.X p

theorem ru (hd : HasDerivAt q v t) (hx : B.X (q t) ≠ 0) :
    HasDerivAt (B.u ∘ q) (B.slopeSpeed (q t) v) t := by
  have he := B.act_d hd
  have hX : HasDerivAt (B.X ∘ q) (B.X v) t := he.fst
  have hY : HasDerivAt (B.Y ∘ q) (B.Y v) t := he.snd
  apply (hY.div hX hx).congr_deriv
  change (B.Y v * B.X (q t)-B.Y (q t)*B.X v)/B.X (q t)^2=_
  unfold slopeSpeed u;field_simp

theorem turn_bound (hg : Rotor g) {p : Plane} (hs : 0 < spin g p) (hx : 0 < B.X p)
    (hw : 0 ≤ wedge (vel g p) v) :
    B.X v ≤ B.tangent g (B.u p) (B.X p)*B.slopeSpeed p v := by
  have ha := B.positive hg _ _ ((B.coords hx.ne') ▸ hs)
  have ht := mul_nonneg B.posN.le hw
  rw [←act_wedge,←B.speed,B.view hx.ne',Polar.polar (B.base hg)] at ht
  unfold tangent slopeSpeed
  rw [show B.X p*B.growth g (B.X p) (B.u p)/B.angular g (B.X p) (B.u p)*
    ((B.Y v-B.u p*B.X v)/B.X p)=B.growth g (B.X p) (B.u p)*(B.Y v-B.u p*B.X v)/
    B.angular g (B.X p) (B.u p) by field_simp,le_div_iff₀ ha]
  apply le_of_mul_le_mul_left _ hx
  unfold growth angular Polar.rate Polar.K Polar.H X Y
  unfold wedge X at ht
  linarith only [ht]

theorem no_touch (hg : Rotor g) (he : q t = B.e) (hs : 0 < spin g B.e)
    (hK : localArc g K B.e) (hst : s < t) (hi : ∀ u ∈ Ico s t, q u ∈ inner K)
    (hc : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ q u ∧ ContinuousAt (deriv q) u)
    (hw : ∀ u ∈ Icc s t, 0 ≤ wedge (vel g (q u)) (deriv q u)) : False := by
  obtain ⟨R,hr,hR⟩ := B.piece hg hs hK
  let x := B.X ∘ q
  let r := B.u ∘ q
  let b := R ∘ r
  let e := fun t => x t-b t
  let c := fun t => B.coeffT g (r t) (x t) (b t)*B.slopeSpeed (q t) (deriv q t)
  have hx : x t=1 := by simp [x,he,B.x_mid]
  have hu : r t=0 := by simp [r,he,B.u_mid]
  have hq := hc.self_of_nhds.1.continuousAt
  have hpos : 0 < B.X (q t) := by change 0 < x t;rw [hx];norm_num
  have hp : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ q u ∧ ContinuousAt (deriv q) u ∧ 0 < x u ∧
      B.Piece g K R (r u) ∧ 0 < spin g (q u) := by
    have h₁ : ContinuousAt x t := B.cont_x.continuousAt.comp hq
    have h₂ : ContinuousAt r t := (B.cont_u hpos.ne').comp hq
    have h₃ := (spin_cont g).continuousAt.comp hq
    rw [←hu] at hR
    filter_upwards [hc,continuousAt_const.eventually_lt h₁ hpos,h₂.tendsto.eventually hR,
      continuousAt_const.eventually_lt h₃ (he.symm ▸ hs)] with _ a b c d
    exact ⟨a.1,a.2,b,c,d⟩
  obtain ⟨a,d,had,hd⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hst had.1)
  have hs' := (le_max_left _ _).trans_lt hv
  have ha := (le_max_right _ _).trans_lt hv
  have hm (u : ℝ) (hu : u ∈ Icc v t) := hd ⟨ha.trans_le hu.1,hu.2.trans_lt had.2⟩
  have hh (u : ℝ) (hu : u ∈ Icc v t) : ContinuousAt c u ∧
      ∃ d, HasDerivAt e d u ∧ d ≤ c u*e u := by
    obtain ⟨hq,hv,hx,⟨h₁,h₂,h₃,h₄⟩,hs⟩ := hm u hu
    change 0 < B.X (q u) at hx
    have hA : HasDerivAt x (B.X (deriv q u)) u := (B.act_d hq.hasDerivAt).fst
    have hB := B.ru hq.hasDerivAt hx.ne'
    have hG : HasDerivAt b (B.tangent g (r u) (b u)*B.slopeSpeed (q u) (deriv q u)) u := h₄.comp u hB
    have hY : Continuous B.Y := by unfold Y act;fun_prop
    have hD : ContinuousAt (fun t => B.slopeSpeed (q t) (deriv q t)) u :=
      ((hY.continuousAt.comp hv).sub (hB.continuousAt.mul (B.cont_x.continuousAt.comp hv))).div
        hA.continuousAt hx.ne'
    have hX : 0 < B.angular g (x u) (r u) := B.positive hg _ _ ((B.coords hx.ne') ▸ hs)
    refine ⟨(B.coeffT_cont hA.continuousAt hG.continuousAt hB.continuousAt hX.ne' h₃.ne').mul hD,
      _,hA.sub hG,?_⟩
    have he := B.turn_bound hg hs hx (hw u ⟨hs'.le.trans hu.1,hu.2⟩)
    change B.X (deriv q u) ≤ B.tangent g (r u) (x u)*B.slopeSpeed (q u) (deriv q u) at he
    have ht := B.tan_diff hX.ne' (show B.angular g (b u) (r u) ≠ 0 from h₃.ne')
    unfold c e
    linarith only [he,congrArg (fun a => a*B.slopeSpeed (q u) (deriv q u)) ht]
  obtain ⟨k,hk,hval⟩ := weighted hv'.le (fun u hu => (hh u hu).1.continuousWithinAt) (fun u hu => (hh u hu).2)
  have he : e v < 0 := by
    obtain ⟨_,_,hx,⟨hr,hp,_,_⟩,_⟩ := hm v ⟨le_rfl,hv'.le⟩
    apply sub_neg.mpr
    apply (div_lt_one hr).mp
    apply inner_lt hp
    rw [←B.ratio_eq hr.ne']
    change B.point (B.u (q v)) (B.X (q v)) ∈ inner K
    rw [←B.coords hx.ne']
    exact hi v ⟨hs'.le,hv'⟩
  exact (hval.trans_lt (mul_neg_of_pos_of_neg hk he)).ne (by simp [e,b,hx,hu,hr])

end Chambers.Wheel.Face