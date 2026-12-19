import SkiesMiddleArea261

/-! All saddle networks in an occupied secondary sink chart
pivot at the upper focus and have only equatorial knots. -/
open Set Function
noncomputable section
namespace Chambers.Chart.Gain
open Chambers.Affine Wheel
variable {f : Coeff} {N : Network f}
theorem interior_side (hf : Rect f) (ha : f 6 ≠ 0) (hk : N.Interior) : N.Sided Y := by
  have hu (a : Space) (hm : a ∈ N.support) (hy : Y a = 0) : 0 < f 6 * Y (compact f a) := by
    have hw : a.2 ≠ 0 := (hk _ hm).ne'
    exact up hf ha hw hy
  have he (v : Space) (hv : v ∈ N.knots) : Y v ≠ 0 := by
    intro he; have hh := hu _ (N.knot_mem hv) he
    simp [(N.isSaddle hv).2.1,Y] at hh
  have hr (a b z) (h : N.Track a b z) (t) : HasDerivAt (Y ∘ z) (Y (compact f (z t))) t :=
    Lyap.Yrate (h.orbit.ode t)
  rcases lt_or_gt_of_ne ha with ha|ha
  · apply N.sided_of_down (L:=Y) (fun _ _ => continuousAt_fst.snd) he
      (fun _ _ _ h t => (hr _ _ _ h t).differentiableAt)
    intro _ _ z h t ht
    rw [(hr _ _ _ h t).deriv]
    exact neg_of_mul_pos_right (hu _ (N.track_mem h t) ht) ha.le
  apply N.sided_of_up (L:=Y) (fun _ _ => continuousAt_fst.snd) he
    (fun _ _ _ h t => (hr _ _ _ h t).differentiableAt)
  intro _ _ z h t ht
  rw [(hr _ _ _ h t).deriv]
  exact pos_of_mul_pos_right (hu _ (N.track_mem h t) ht) ha.le

end Chambers.Chart.Gain

namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Ascend
open Ascend.Basin (Area)
open Bautin (model)
open FourCycles (Params)
variable {p : Params} {m : Plane}

theorem area_tags (h : Area p) (hq : 0<p.q) (hc : p.C<0) :
    angularTag (model p)=3 ∧ leadingTag (model p)=2 := by
  constructor
  · have ht := mul_pos (sq_pos_of_pos h.k_pos) h.contrast
    have ha : 0<delta (model p) := by
      unfold Params.k at ht
      simp [delta,Binary.delta,model]
      linarith only [ht]
    exact ite_eq_left ha
  simp [leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient,model,
    mul_neg_of_pos_of_neg hq hc,(lt_trans hc hq).le]

theorem secondary_control (h : Area p) (hq : 0<p.q) (hc : p.C<0)
    (hy : 0<m.2) (hm : Crowded (model p) m) (hs : SimpleZeros (model p))
    (hh : (Zeros.saddles (model p)).Nonempty) : Control (model p) m := by
  obtain ⟨hg,hl⟩ := area_tags h hq hc
  have hw := choice_if h.infinity hs hg hl hh (area_offset h hq hc)
  intro N
  obtain ⟨hn,hv|hv⟩ := hm.choice h.infinity hs hg hw N
  swap;exact ⟨hn,hv⟩
  have hk := Gain.interior_side (by simp [Rect,model]) h.g_pos.ne' hv
  obtain ⟨x,hx⟩ := N.inhabit
  have ha := pos_of_mul_pos_right (Gain.network_mark hn hk (N.knot_mem hx)) hy.le
  have hb := N.isSaddle hx
  have he := hv x (N.knot_mem hx)
  obtain ⟨_,hd⟩|⟨hr,_⟩ := hb.2.2
  swap;exact (he.ne' hr).elim
  let y := affine x
  have hp : 0<y.2 := div_pos ha he
  have hz : p.field.eval y=0 := (evalu _ _).trans (finite_zero he.ne' hb.2.1).2
  have hdet := (Basin.axis_zero h hz).2.2.2.1
  have hneg := FourCycles.Confinement.slope_neg p (h.bounds hq) hp (.inr hc.le)
  have hpos : 0<det (model p) y := by
    rw [←field_det,model_field,hdet]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hp) hneg
  exact (hd.not_gt hpos).elim

end Chambers.Skies.Median