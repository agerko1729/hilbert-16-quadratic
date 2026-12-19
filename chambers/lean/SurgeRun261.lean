import SurgeSignal261
import SurgeVent261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
variable {z:Slice×Plane} {y:ℝ} {f:Coeff}
abbrev Track:=(Slice×Plane)×ℝ
def side (v:Track):Arc:=(v.1.1,v.2)
def pair (q C:ℝ) (v:Track):Slice×Plane:=(move q C (side v),send q C (side v) v.1.2)
def focus (q C:ℝ) (z:Slice×Plane):Prop:=tr (F q C z.1) z.2^2<4*det (F q C z.1) z.2
theorem course (h:Area q C r):Tendsto (pair q C) (𝓝 ((r,m),0)) (𝓝 (r,m)):=by
  let k:=((r,m),(0:ℝ))
  have hc:Clear q C (r,0):=(start h.T h.zone).1
  have hs:ContinuousAt side k:=by unfold side;fun_prop
  have ht:ContinuousAt (fun v:Track=>(side v,v.1.2)) k:=hs.prodMk continuous_fst.snd.continuousAt
  have h₁:Tendsto (move q C ∘ side) (𝓝 k) (𝓝 (move q C (r,0))):=(moving hc).tendsto.comp hs.tendsto
  have h₂:Tendsto ((fun a:Arc×Plane=>send q C a.1 a.2) ∘ (fun v:Track=>(side v,v.1.2))) (𝓝 k)
      (𝓝 (send q C (r,0) m)):=(sendAt (m:=m) hc).tendsto.comp ht.tendsto
  rw [begin h] at h₁
  rw [mark_init h] at h₂
  exact h₁.prodMk_nhds h₂
theorem baseFocus (hg:m∈(field (F q C r)).good):∀ᶠz in 𝓝 (r,m),focus q C z:=by
  have hc:Continuous (fun v:Slice×Plane=>(F q C v.1,v.2)):=
    ((continuous_iff_continuousAt.mpr (fun v=>(cont q C v).continuousAt)).comp continuous_fst).prodMk continuous_snd
  have ha:Continuous (fun v:Slice×Plane=>tr (F q C v.1) v.2^2):=(Zeros.tr_continuous.comp hc).pow 2
  have hb:Continuous (fun v:Slice×Plane=>4*det (F q C v.1) v.2):=continuous_const.mul (Zeros.det_continuous.comp hc)
  exact ha.continuousAt.eventually_lt hb.continuousAt (by simpa [field_trace,field_det] using hg.2)
structure Safe (q C y:ℝ) (w:Track):Prop where
  clear:Clear q C (side w)
  high:high q C w.2
  draft:vent q C (side w) w.1.2
  x:falling (X q C) (side w)
  s:falling (size q C) (side w)
  go:focus q C (pair q C w)
  sees:Sees q C (pair q C w).1 (pair q C w).2 y
theorem corridor (h:Camp f q C r m) (hh:Sees q C r m y) (hg:m∈(field (F q C r)).good):
    ∃T>0,∀ᶠv in 𝓝 (r,m),∀ t∈Icc 0 T,Safe q C y (v,t):=by
  apply Ascend.Motion.duration
  have hc:ContinuousAt side ((r,m),0):=by unfold side;fun_prop
  have hd:=h.area
  have hv:=course (m:=m) hd
  have hg':∀ᶠw:Track in 𝓝 ((r,m),0),high q C w.2:=continuousAt_snd.eventually (strong hd)
  filter_upwards [hc.eventually (start (C:=C) hd.T hd.zone).1.stable,hg',draft hd h.zero h.top,
    hc.eventually (drop hd),hv.eventually (baseFocus hg),hv.eventually (hh.stable h.zero)] with w a b c d e f
  exact ⟨a,b,c,d.1,d.2,e,f⟩
end Sweep
end Chambers.Rock.Surge