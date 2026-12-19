import LagoonSame261

/-! Damping-root tests that survive near a split marked source. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Laguna
open FourCycles (Params)
def slack (p:Params):=p.α+p.A*p.θ
set_option maxHeartbeats 1200000 in
theorem cdata (h:(data f).indefinite) (hb:0<f 4) (hs:0<smallY f):
    ContinuousAt (fun f=>(data f).β) f ∧ ContinuousAt (fun f=>(data f).θ) f ∧ ContinuousAt (fun f=>slack (data f)) f:=by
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
  have hz : ContinuousAt (fun f => (data f).xNull (data f).A) f :=
    hA.neg.div (hP.mul hA) (by positivity)
  have hm : ContinuousAt (fun f => (data f).α) f:=by
    have h₄ := (continuousAt_const : ContinuousAt (fun _ : Coeff=> (1:ℝ)) f)
    exact (((((hq.mul (hz.pow 2)).add (((h₄.sub hA).add hA).mul hz)).add (hC.mul (hA.pow 2))).add
      (he.mul hA)).add hj).neg.div (h₄.add hA) h₂
  exact ⟨hh,ht,hm.add (hA.mul ht)⟩
variable {c:RChart} {m:Plane} (h:Range c) (w:c.Roots)
include h w
theorem strong (hb:0<c.B) (he:c.field.eval m=0) (hy:0<m.2) (ht:0<c.field.trace m)
    (ha:Tests.Present c.field m):w.params.θ<w.params.β:=by
  by_contra! hh
  have h₁:=Tests.three (h.indefinite w) hh (w.change.equilibrium he) (Tests.Roots.mot w hy)
  have h₂:=Tests.Roots.back w (by norm_num) h₁
  obtain ⟨G,hG,hg⟩:=ha.resolve_left ht.ne'
  have hm:0< -1*c.B*c.field.trace m:=(h₂.2 G hG hg).1
  linarith only [hm,mul_pos ht hb]
theorem bottom (he:c.field.eval m=0) (hy:m.2<0) (ha:Tests.Present c.field m):
    w.params.flipped.α=0 ∨ FourCycles.Saddle.matched w.params.flipped:=by
  have hp:=h.indefinite w
  let u:=w.params.flipConjugacy hp.1.ne'
  have hh:0<(u.map (w.change.map m)).2:=div_pos (neg_pos.mpr (Tests.Roots.neg w hy)) hp.1
  exact Tests.present_match (w.params.flipped.saddleRange_of_cases (.inl (w.params.flipped_indefinite hp)))
    (u.equilibrium (w.change.equilibrium he)) hh ((ha.map w.change (Tests.Roots.scalar w m)).map u (Tests.flip_trace hp.1 _))
theorem lower_excluded (he:c.field.eval m=0) (hy:m.2<0) (hb:0<w.params.β) (hv:0<slack w.params):
    ¬Tests.Present c.field m:=by
  intro ha
  have hp:=h.indefinite w
  obtain ⟨h₁,h₂⟩:=w.params.flipped_residues hp.1
  have hn:w.params.flipped.α<0:=by rw [h₁];exact div_neg_of_neg_of_pos (neg_neg_of_pos hb) hp.1
  have hm:=(bottom h w he hy ha).resolve_left hn.ne
  have hh:=(FourCycles.Saddle.source_test _ (w.params.flipped_indefinite hp) hn.le hm).1
  rw [h₂,lt_div_iff₀ hp.1] at hh
  change w.params.θ*w.params.A< -w.params.α at hh
  unfold slack at hv;linarith only [hh,hv]
theorem no_second (hb:0<c.B) (he:c.field.eval m=0) (hy:0<m.2) (ht:0<c.field.trace m)
    (ha:Tests.Present c.field m) {n:Plane} (hn:c.field.eval n=0) (hk:n.2<0):¬Tests.Present c.field n:=by
  intro hj
  have hp:=h.indefinite w
  have hu:=strong h w hb he hy ht ha
  have hv:=Tests.present_match (w.params.saddleRange_of_cases (.inl hp))
    (w.change.equilibrium he) (Tests.Roots.mot w hy) (ha.map w.change (Tests.Roots.scalar w m))
  exact ((FourCycles.Saddle.theta_pos _ hp).trans hu).not_ge (Tests.residues hp hv (bottom h w hn hk hj)).1
end Laguna
end Chambers.Sct.Inlet
