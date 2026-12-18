import SctExit261

/-! The open exclusion tests expressed through the
    uniquely normalized damping roots. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open FourCycles (Params)
variable {f : Coeff} {c : RChart} {p : Params}

def amp (f : Coeff) := Real.sqrt ((f 1)^2+4*f 4*(1+2*f 3)*f 6)
def largeY (f : Coeff) := (amp f-f 1)/(2*f 4)
def smallY (f : Coeff) := (amp f+f 1)/(2*f 4)
def data (f : Coeff) : Params :=
  ⟨f 3,f 5/(f 4)^2,largeY f/smallY f,f 2/((f 4)^2*smallY f),f 0/(f 4*smallY f)^2⟩

theorem speeds (h : 0<(project f).B) (w : (project f).Roots) :
    largeY (Chart.process f)=w.r ∧ smallY (Chart.process f)=w.s := by
  let g := Chart.process f
  have hp : 0<g 4 := h
  have ha : amp g=g 4*(w.r+w.s) := by
    have he : (g 1)^2+4*g 4*(1+2*g 3)*g 6=(g 4*(w.r+w.s))^2 := by
      have h₁ : g 1=g 4*(w.s-w.r) := w.sum
      have h₂ : (1+2*g 3)*g 6=g 4*w.s*w.r := w.prod
      rw [h₁]
      linear_combination 4*g 4*h₂
    rw [amp,he,Real.sqrt_sq (mul_pos hp (add_pos w.hr w.hs)).le]
  have he : g 1=g 4*(w.s-w.r) := w.sum
  change largeY g=w.r ∧ smallY g=w.s
  unfold largeY smallY
  rw [ha,he]
  constructor <;> field_simp <;> ring

theorem back_data (h : 0<(project f).B) (w : (project f).Roots) : data (Chart.process f)=w.params := by
  rw [data,(speeds h w).1,(speeds h w).2];rfl

theorem Face.process (h : Face f) : ContinuousAt Chart.process f := by
  apply change_contAt (M:=Chart.shear) (v:=Chart.offset) _ _ continuousAt_id (Chart.shear_direct h.mixed).ne'
  · unfold Chart.shear;fun_prop
  have hh (i : Fin 12) : ContinuousAt (fun g : Coeff => g i) f := (continuous_apply i).continuousAt
  exact ((hh 8).sub (((hh 7).mul (hh 11)).div (hh 10) h.mixed)).prodMk (hh 7)

def pressure (p : Params) := p.θ-p.β*p.f p.p

def weakBound (p : Params) := p.p<p.pStar ∨ 1/3<p.q ∨ pressure p<0 ∨
  p.β < (1+p.A)*125*p.k*p.θ/32

theorem weakBound.excludes (h : weakBound p) : ¬deep p := by
  rintro ⟨⟨ha,⟨hp,hq,hC,ht⟩,hα,hβ,hu,hf⟩,hk⟩
  rcases h with h|h|h|h
  · exact h.not_gt hu
  · exact h.not_gt hq
  · exact (show 0<pressure p from sub_pos.mpr (by
      rwa [mul_comm,←lt_div_iff₀ (ht.trans hβ)])).not_gt h
  exact h.not_gt hk

set_option maxHeartbeats 1200000 in
theorem data_near (h : (data f).indefinite) (hb : 0<f 4) (hs : 0<smallY f) (hu : weakBound (data f)) :
    ∀ᶠ g in 𝓝 f, weakBound (data g) := by
  have hy : ContinuousAt smallY f ∧ ContinuousAt largeY f := by
    have hv : 2*f 4≠0 := by positivity
    constructor
    · unfold smallY amp;fun_prop (disch:=assumption)
    unfold largeY amp;fun_prop (disch:=assumption)
  have hq : ContinuousAt (fun f => (data f).q) f := (continuous_apply 3).continuousAt
  have hA : ContinuousAt (fun f => (data f).A) f := hy.2.div hy.1 hs.ne'
  have hC : ContinuousAt (fun f => (data f).C) f := by unfold data;dsimp only;fun_prop (disch:=first | assumption | positivity)
  have he : ContinuousAt (fun f => (data f).e) f := by
    exact (continuous_apply 2).continuousAt.div (((continuous_apply 4).continuousAt.pow 2).mul hy.1) (by positivity)
  have hj : ContinuousAt (fun f => (data f).j) f := by
    exact (continuous_apply 0).continuousAt.div (((continuous_apply 4).continuousAt.mul hy.1).pow 2) (by positivity)
  have ha : 0<(data f).A := h.1
  have h₀ : 0<(data f).q := h.2.2.1
  have hk : 0<(data f).k := sub_pos.mpr h.2.2.2
  have hkk : ContinuousAt (fun f => (data f).k) f := continuousAt_const.sub hq
  have hp : ContinuousAt (fun f => (data f).p) f := hA.div (continuousAt_const.add hA) (by positivity)
  have h₁ : (data f).k*(1+2*(data f).q)^2≠0 := by positivity
  have h₂ : 1+(data f).A≠0 := by positivity
  have h₃ : (1+2*(data f).q)*(-1)≠0 := by positivity
  have hP : ContinuousAt (fun f => 1+2*(data f).q) f := continuousAt_const.add (continuousAt_const.mul hq)
  have ht : ContinuousAt (fun f => (data f).θ) f :=
    hC.add ((hq.mul (continuousAt_const.add hq)).div (hkk.mul (hP.pow 2)) h₁)
  have hx : ContinuousAt (fun f => (data f).xNull (-1)) f :=
    hA.neg.div (hP.mul continuousAt_const) h₃
  have hh : ContinuousAt (fun f => (data f).β) f := by
    have ht := (continuousAt_const : ContinuousAt (fun _ : Coeff=> (-1:ℝ)) f)
    have hz := (continuousAt_const : ContinuousAt (fun _ : Coeff=> (1:ℝ)) f)
    exact (((((hq.mul (hx.pow 2)).add (((hz.sub hA).add ht).mul hx)).add (hC.mul (ht.pow 2))).add
      (he.mul ht)).add hj).div (hz.add hA) h₂
  have hu' : ContinuousAt (fun f => pressure (data f)) f := by
    unfold pressure Params.f;fun_prop (disch:=first | assumption | positivity)
  rcases hu with hu|hu|hu|hu
  · have hc : ContinuousAt (fun f => (data f).p-(data f).pStar) f := by unfold Params.pStar;fun_prop
    exact (hc.eventually_lt_const (sub_neg.mpr hu)).mono (fun _ he => .inl (sub_neg.mp he))
  · exact (hq.eventually_const_lt hu).mono (fun _ he => .inr (.inl he))
  · exact (hu'.eventually_lt_const hu).mono (fun _ he => .inr (.inr (.inl he)))
  have hc : ContinuousAt (fun f => (data f).β-(1+(data f).A)*125*(data f).k*(data f).θ/32) f := by fun_prop
  exact (hc.eventually_lt_const (sub_neg.mpr hu)).mono (fun _ he => .inr (.inr (.inr (sub_neg.mp he))))

theorem Face.shallow_of (h : Face f) (hb : 0<(project f).B)
    (w : (project f).Roots) (he : weakBound w.params) : OpenShallow f := by
  rw [←back_data hb w] at he
  have hv := data_near (f:=Chart.process f) (by rw [back_data hb w];exact h.positive.indefinite w)
    hb (by rw [(speeds hb w).2];exact w.hs) he
  filter_upwards [h.process.tendsto.eventually hv] with g hg _ hb w
  rw [←back_data hb w]
  exact hg.excludes

theorem Face.damping (h : Face f) (hd : 0<(project f).d) : OpenShallow f := by
  have hc : ContinuousAt (fun g : Coeff => (project g).d) f := (continuous_apply 1).continuousAt.comp h.process
  filter_upwards [hc.eventually_const_lt hd] with g hg he hb w hw
  have hr : w.r<w.s := sub_pos.mp (pos_of_mul_pos_right (w.sum ▸ hg) hb.le)
  have ht : w.params.A<1 := (div_lt_one w.hs).mpr hr
  have ha := hw.1.1
  have hq := hw.1.2.1.2.1
  have hm := hw.1.2.2.2.2.1
  have hk : w.params.p<1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [ht])
  unfold Params.pStar Params.k at hm
  linarith only [hq,hm,hk]

end Chambers.Sct
