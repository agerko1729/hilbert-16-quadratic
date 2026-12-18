import ReedView261
import SctContinuous261

/-! A one-orbit chamber approaching a dry
    trace wall induces a nearby secant detuning. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open Chambers.Affine
theorem c_time {r:View} (h:r.Valid):ContinuousAt View.t r:=by
  have hv:Continuous (fun f:Coeff=>Real.sqrt (det f 0)):=by unfold det;fun_prop
  have hc:ContinuousAt View.c r:=(hv.continuousAt.comp h.cont_back).inv₀ (Real.sqrt_pos.mpr h.sole_back.2.1).ne'
  have hj:Continuous (fun v:Coeff×Plane=>determinant (v.2,act (jac v.1 0) v.2)):=by unfold act jac determinant Affine.wedge;fun_prop
  have hd:ContinuousAt View.H r:=hj.continuousAt.comp ((hc.smul h.cont_back).prodMk continuousAt_snd)
  have hu:Continuous (fun x:View=>tr x.f 0):=by unfold tr View.f;fun_prop
  have he:Continuous (fun x:View=>x.f 7):=by unfold View.f;fun_prop
  exact ((hu.continuousAt.div he.continuousAt h.mark.ne').mul (continuousAt_snd.snd.pow 2)).div hd h.frame.2.1.ne'

theorem cont_view {b:Site→Plane} (ha:ContinuousAt a v) (hb:ContinuousAt b v):
    ContinuousAt (fun w:Site=>view w (a w) (b w)) v:=by
  apply ContinuousAt.prodMk _ (hb.sub ha)
  apply continuousAt_pi.mpr
  intro i;fin_cases i <;>simp [Ascend.Basin.Turn.central,decode] <;>fun_prop

theorem trace (k:onlyAt (F v) (a v)):tr (view v (a v) m).f 0=tr (F v) (a v):=by
  change tr (Ascend.Basin.Turn.central (decode v) (a v)) 0=_
  simpa only [zero_add] using (laws k 0).2.1
def NearOne (f:Coeff) (v:Site):=∃ᶠ w in 𝓝 v,Initial w ∧ JoinedIn U f (F w)
def Approach (f:Coeff) (P:Base):=∃ᶠ w:Base×ℝ in 𝓝 (P,0),w.1.Valid ∧ w.2∈Ioo 0 (w.1.stop 0) ∧
    JoinedIn U (reverse f) (w.1.op.F 0 w.2)

theorem detune {r:View} (h:r.Valid) (he:tr r.f 0<0) (hg:(tr r.f 0)^2<4*det r.f 0):
    -r.t∈Ioo 0 (r.out.stop 0):=by
  have hr:=h.strong.eigenvalues 0
  rw [act_zero,add_zero,smul_tr,smul_det] at hr
  have hk:=r.out.test 0 r.t
  rw [hr.1,hr.2] at hk
  refine ⟨neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos he h.mark)
    (sq_pos_of_pos h.top)) h.frame.2.1),?_⟩
  apply (lt_div_iff₀ (h.valid.length 0)).mpr
  nlinarith only [hk,mul_pos (sq_pos_of_pos h.frame.1) (sub_pos.mpr hg)]
theorem compact_ray (k:Peak v a) (hz:(decode v).α=0) (hd:Dry v) (hm:Crest v m) (hf:NearOne f v):
    (view v (a v) m).Valid ∧ Approach f (view v (a v) m).out:=by
  obtain ⟨b,hb,hv,hB⟩:=hm.branch k.well
  let r(w:Site):=view w (a w) (b w)
  have hu:onlyAt (F v) (a v):=(sole k).self_of_nhds hd
  have hy:(a v).2<(b v).2:=by rw [hv,(Fade.focus k hz).1];exact hm.above k.well
  have hh:(r v).Valid:=valid k.well hu (hv.symm ▸ hm) k.height hy
  have ht:tr (r v).f 0=0:=(trace hu).trans ((Ascend.trace ..).symm.trans (k.trace_eq.mpr hz))
  have ha:=k.smooth.continuousAt
  have hc:ContinuousAt r v:=cont_view ha hb.continuousAt
  have hp:Continuous (fun r:View=>(tr r.f 0)^2-4*det r.f 0):=by unfold tr det View.f;fun_prop
  have hg:(tr (r v).f 0)^2-4*det (r v).f 0<0:=by rw [ht];linarith only [hh.sole.2.1]
  have hr:∀ᶠ w in 𝓝 v,Initial w → JoinedIn U f (F w) → (r w).out.Valid ∧
      -(r w).t∈Ioo 0 ((r w).out.stop 0) ∧ JoinedIn U (reverse f) ((r w).out.op.F 0 (-(r w).t)):=by
    filter_upwards [hB,ha.snd.eventually_lt hb.continuousAt.snd hy,k.place,
      hc.eventually (hp.continuousAt.eventually_lt_const hg)] with w hm hy hk ht hi hj
    have hk:=hk hi.place hj.target_mem
    have hu:=hk.sink.1
    have hv:(r w).Valid:=valid hi.well hu hm hk.pos hy
    refine ⟨hv.valid,detune hv ((trace hu).trans_lt hk.sink.2) (sub_neg.mp ht),?_⟩
    rw [Base.op_shear]
    have h₁:=hj.trans ((residual hu).joined id_pos hj.target_mem)
    have h₂:=h₁.trans (joined_scale h₁.target_mem hv.frame.1)
    exact reverse_joins (h₂.trans (hv.strong.joined (det_inv_pos hv.frame.2.1) h₂.target_mem))
  have hlim:Tendsto (fun w=>((r w).out,-(r w).t)) (𝓝 v) (𝓝 ((r v).out,0)):=by
    have hi:ContinuousAt (fun w=>((r w).out,-(r w).t)) v:=(hh.cont.comp hc).prodMk (((c_time hh).comp hc).neg)
    simpa only [Rotate.pause ht,neg_zero] using hi.tendsto
  rw [←hv]
  exact ⟨hh,hlim.frequently ((hf.and_eventually hr).mono (fun _ h=>h.2 h.1.1 h.1.2))⟩
end Chambers.Sct.Jump.Reed
