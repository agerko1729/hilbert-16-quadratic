import ShoalProper261
/-! Coordinates adapted to a vanishing second-order
    pair. The last coordinate is the signed distance
    in j from the trace sheet. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)

open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Patch
open RootsChart (coeff cut Smooth cut_smooth)
abbrev Face:=Space×ℝ
abbrev Book:=(Face×ℝ)×ℝ
def base (v:Site):Face:=(axis v,v.2.2.1)
def zero (v:Site):Book:=((base v,0),0)
def form (w:Book):Site:=paint w.1.1.1 w.1.1.2 w.2
def page (w:Face):=form ((w,0),0)
def args (a:Site→Plane) (w:Book):= ((FourCycles.Flow.coefficients (decode (form w)).field,a (form w)),w.1.2)
variable (k:Peak v a) (hq:Quint v)
theorem hasTrace (k:Peak v a) (hq:Quint v):ZeroTrace (decode v).field (a v):=by
  obtain ⟨he,hw⟩:=focus k hq.1
  rw [he];exact hw.zt
include k hq
theorem at_base:form (zero v)=v:=by
  have h:=proper k.well k.excess hq
  obtain ⟨_,hj⟩:=ChamberWeakPath.values h.1
  change v.2.2.2=cap (axis v) v.2.2.1 at hj
  unfold form zero base paint
  dsimp only
  rw [add_zero,←hj];rfl
theorem at_args:args a (zero v)=Confinement.origin (decode v).field (a v):=by rw [args,at_base k hq];rfl
omit hq in
theorem form_reg:AnalyticAt ℝ form (zero v):=by
  have ht:1+2*v.1.1≠0:=by linarith only [k.q]
  unfold form paint cap ChamberWeakPath.jh canvas Params.t zero base axis
  apply ContDiffAt.analyticAt;fun_prop (disch:=assumption)
theorem tends:Tendsto form (𝓝 (zero v)) (𝓝 v):=by simpa only [at_base k hq] using (form_reg k).continuousAt.tendsto
theorem args_reg:AnalyticAt ℝ (args a) (zero v):=by
  have h:AnalyticAt ℝ (fun z=>(Flow.coefficients (decode z).field,a z)) (form (zero v)):=by
    rw [at_base k hq];exact (Jump.smooth k.q).prod k.smooth
  exact (h.comp (form_reg k)).prod (analyticAt_snd.comp analyticAt_fst)
theorem at_mark:∀ᶠ w in 𝓝 (zero v),vel (F (form w)) (a (form w))=0:=(tends k hq).eventually k.solve
theorem page_tends:Tendsto page (𝓝 (base v)) (𝓝 v):=by
  exact (tends k hq).comp ((tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds)
theorem sheet:∀ᶠ w in 𝓝 (base v),a (page w)=Focus.mark (decode (page w)) ∧
    Focus.Weak (decode (page w)) ∧ Domain w.1:=by
  have ht:=page_tends k hq
  have ho:=proper k.well k.excess hq
  have hc:=((works k.q).prodMk k.smooth.continuousAt).tendsto.comp ht
  have hp:0<det (F v) (a v):=k.pos.trans_eq (Ascend.determinant ..)
  have hs:ContinuousAt (fun w:Site=>(1+(decode w).A)*(decode w).θ) v:=
    (continuousAt_const.add continuousAt_snd.fst).mul (at_theta k.q k.well.mode.2.2.2)
  filter_upwards [ht.eventually k.solve,continuousAt_fst.eventually ho.domain.near,
    ht.eventually (k.smooth.continuousAt.snd.eventually_const_lt k.height),
    hc.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt hp),
    ht.eventually (hs.eventually_lt (at_beta k.q k.well.mode.1) k.excess)] with w he hd hy hh hb
  have hz:(decode (page w)).α=0:=by simp [page,form,alpha_paint hd]
  let p:=decode (page w)
  have hi:1<p.A:=lt_trans (by norm_num:1<(2:ℝ)) ((above hd.1 hd.2.1).trans hd.2.2.2.1)
  have hq:p.indefinite:=⟨hd.pos,hd.2.2.1,hd.1,by change w.1.1.1<1;linarith only [hd.2.1]⟩
  have h₁:Bounds p:=⟨⟨hd.1,hd.2.1,hd.2.2.1.ne',Saddle.theta_pos _ hq⟩,hi,hz.ge,hb.le⟩
  obtain ⟨m,hm,hl,h₀,h₃,_,_,_,hv⟩:=limiting_mark _ h₁
  have heq:a (page w)=m:=by
    by_contra hn
    exact hh.not_gt ((Ascend.determinant ..).symm.trans_lt (hv _ hy.le hn ((Ascend.evalu ..).trans he)))
  obtain ⟨e,hf⟩:=weak_at_limit h₁ ⟨hm,hl⟩ h₀ h₃ hz
  exact ⟨heq.trans e,hf,hd⟩
omit k hq
variable (H:Signed (decode v).field (a v))
def gap:=Signed.gap H ∘ args a
def W₀ (w:Face×ℝ):=gap H (w,0)
def W:=cut (cut (W₀ H) (fun _=>0)) (fun _=>0)
def J:=cut (gap H) (fun _=>0)
include k hq
theorem gap_reg:Smooth (gap H) (zero v):=by
  have hg:=Signed.gap_analytic H
  rw [←at_args k hq] at hg
  exact fun n=>(hg.comp (args_reg k hq)).contDiffAt
theorem phys:∀ᶠ w in 𝓝 (zero v),0<w.1.2 → D a (w.1.2,form w)=w.1.2*gap H w:=by
  have ht:=(args_reg k hq).continuousAt.tendsto
  rw [at_args k hq] at ht
  filter_upwards [ht.eventually (Signed.physical H),at_mark k hq] with w hg he hr
  exact hg hr ((Ascend.evalu ..).trans he)
theorem W_reg:Smooth (W H) (base v,0):=by
  have hz:Smooth (fun _ : Face=>(0:ℝ)) (base v):=fun n=>contDiffAt_const
  have hf:Smooth (W₀ H) (base v,0):=fun n=>
    (gap_reg k hq H n).comp (base v,0) (contDiffAt_id.prodMk contDiffAt_const)
  exact cut_smooth (cut_smooth hf hz rfl) hz rfl
theorem J_reg:Smooth (J H) (zero v):=cut_smooth (gap_reg k hq H) (fun _=>contDiffAt_const) rfl
end Patch

end Chambers.Sct.Jump.Shoal
