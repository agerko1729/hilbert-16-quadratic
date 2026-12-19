import AscendValeNegative261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles Confinement
open ChamberWeakBound (X label coeff)
variable {L : ℝ}
def angle (p : Params) : Plane := (p.q,p.C)
def sheet₀ (z : Plane) : Params := form (z,0)
def weight (p : Params) (L : ℝ) := L*coeff p.k
def cap₀ (p : Params) (L : ℝ) := ChamberWeakBound.ceiling p (weight p L)
def cap (p : Params) (L : ℝ) :=
  if 0<p.q then cap₀ p L else ChamberWeakBound.limit p (weight p L)
def admissible (p : Params) (L : ℝ) := p.q<0 → L<brink p

theorem upper_loop (u : Cross p m r) : ∃ H : Loop p.field,∀ t,0<(H.z t).2 := by
  have hh := upper_orbit u.periodic u.surrounds u.zero u.pos
  exact ⟨u.L,fun t => hh (mem_range_self t)⟩

theorem limits (h : Mark p) (ht : Contact p) (hl : label p≤L) (hv : admissible p L) :
    p.A<cap p L ∧ p.β≤weight p L*p.A := by
  obtain ⟨_,hh,_⟩ := ht
  obtain ⟨H,hH⟩ := upper_loop hh
  have hp := h.theta.trans h.toArea.back
  have hx := X_pos h.toArea
  have hm := ChamberWeakBound.physical h.toArea.pos (by linarith only [h.low]) h.right hp h.pole H hH hl
  refine ⟨?_,(ChamberWeakBound.caps h.toArea.pos h.k_pos (by linarith only [h.low]) hp hl).1 hx⟩
  unfold cap
  rcases h.ne.lt_or_gt with hq|hq
  · rw [ite_eq_right hq.not_gt]
    exact hm.2.1 hq h.theta hx (hv hq)
  rw [ite_eq_left hq]
  exact hm.1 hq h.theta hx

theorem weight_cont (L : ℝ) : Continuous (fun z : Plane => weight (sheet₀ z) L) := by
  simp only [weight,coeff,Params.k,sheet₀,form];fun_prop

theorem heat {v : Plane} (hd : -(1/2)<v.1) (he : v.1<1) :
    ContinuousAt (fun z => (sheet₀ z).θ) v := by
  have ha : 0<1+2*v.1 := by linarith
  have hk := sub_pos.mpr he
  simp only [Params.θ,Params.k,sheet₀,form];fun_prop (disch := positivity)

theorem cap₀_cont {v : Plane} (hq : 0<v.1) (he : v.1<1) (hθ : 0<(sheet₀ v).θ) (hl : 0<L) :
    ContinuousAt (fun z : Plane => cap₀ (sheet₀ z) L) v := by
  have hk := sub_pos.mpr he
  have hq' : 0<(sheet₀ v).q := hq
  have hk' : 0<(sheet₀ v).k := hk
  have hfrac : ContinuousAt (fun z : Plane => (1-z.1)/z.1) v := by fun_prop (disch := positivity)
  have hex : ContinuousAt (fun z : Plane => -1-z.1) v := by fun_prop
  have hp : ContinuousAt (fun z : Plane => ((1-z.1)/z.1)^(-1-z.1)) v :=
    hfrac.rpow hex (.inl (by positivity))
  have ht := heat (by linarith only [hq]) he
  have hw := (weight_cont L).continuousAt (x:=v)
  have hv : 0<weight (sheet₀ v) L := by unfold weight coeff Params.k sheet₀ form;positivity
  have hg : 0<ChamberWeakBound.gain (sheet₀ v) := by unfold ChamberWeakBound.gain Params.k sheet₀ form;positivity
  have hc : ContinuousAt (fun z => ChamberWeakBound.gain (sheet₀ z)) v := by
    simp only [ChamberWeakBound.gain,Params.k,sheet₀,form];fun_prop (disch := positivity)
  unfold cap₀ ChamberWeakBound.ceiling
  have hn : ContinuousAt (fun z => (sheet₀ z).k) v := by change ContinuousAt (fun z : Plane => 1-z.1) v;fun_prop
  have hj : ContinuousAt (fun z => (sheet₀ z).q) v := continuousAt_fst
  have hf₁ := (hw.div ht hθ.ne').rpow hn (.inl (div_pos hv hθ).ne')
  have hf₂ := (hf₁.div hc hg.ne').rpow (hj.inv₀ hq.ne')
    (.inl (div_pos (Real.rpow_pos_of_pos (div_pos hv hθ) _) hg).ne')
  exact (continuousAt_const.max (continuousAt_const.mul (hn.div hj hq.ne'))).max hf₂

theorem cap_cont {v : Plane} (h : Index (sheet₀ v)) (hl : 0<L) (ha : admissible (sheet₀ v) L) :
    ContinuousAt (fun z => cap (sheet₀ z) L) v := by
  rcases h.ne.lt_or_gt with hq|hq
  swap
  · refine (cap₀_cont hq h.right h.theta hl).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds hq)] with z hz using ite_eq_left hz
  have hn := neg_pos.mpr hq
  have hk := h.k_pos
  have hv : 0<weight (sheet₀ v) L := by unfold weight coeff;positivity
  have hp : 0<(sheet₀ v).k*(sheet₀ v).θ+(sheet₀ v).q*weight (sheet₀ v) L := by
    have hh := (lt_div_iff₀ (mul_pos hn (Real.sqrt_pos.mpr hk))).mp (ha hq)
    unfold weight coeff
    linarith only [mul_lt_mul_of_pos_left hh hk]
  have ht := heat h.low h.right
  have hw := (weight_cont L).continuousAt (x:=v)
  have hk' : ContinuousAt (fun z => (sheet₀ z).k) v := by change ContinuousAt (fun z : Plane => 1-z.1) v;fun_prop
  have hj : ContinuousAt (fun z => (sheet₀ z).q) v := continuousAt_fst
  have he : ContinuousAt (fun z => ChamberWeakBound.limit (sheet₀ z) (weight (sheet₀ z) L)) v := by
    have hh := (continuousAt_const (y:=(4:ℝ))).mul hw
    have hj' := (hh.div ((hk'.mul ht).add (hj.mul hw)) hp.ne').rpow (hj.neg.inv₀ hn.ne')
      (.inl (div_pos (mul_pos (by norm_num) hv) hp).ne')
    exact continuousAt_const.max hj'
  apply he.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually_mem (Iio_mem_nhds hq)] with z hz using ite_eq_right hz.not_gt

end Chambers.Ascend.Basin.Vale
