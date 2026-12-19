import KeelOmen261

/-! If the chamber cannot reach the ordinary
    trace sheet, its initial regular members
    satisfy a closed focal inequality. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
def Label (f:Coeff) (v:Site):=Initial v ∧ JoinedIn U f (F v)
def Settle (f:Coeff) (v:Site):=∃ᶠ w in 𝓝 v,w.1=v.1 ∧ Label f w
theorem Arrive.settle (h:Arrive f v):Settle f v:=(from_left v).frequently (h.mono fun _ hw=>⟨rfl,hw⟩)
theorem Roof.settle (h:Roof f u) (hv:v∈ridge f u):Settle f v:=by
  apply mem_closure_iff_frequently.mp
  apply closure_minimal (t:=closure {w:Site | w.1=v.1 ∧ Label f w}) _ isClosed_closure hv
  intro w hw
  rw [←(h.skeleton hv).1,hw.1]
  exact mem_closure_iff_frequently.mpr hw.2.arrive.settle
theorem Frame.label (h:Frame v a) (hf:Blocked f) (hv:Label f v):∃ x,Solo a v x:=h.linked hv.2 hf.one

def valueS (v:Site):=Fade.score (decode v)
def marginA (v:Site):=(decode v).R (decode v).A
theorem smooth_margin (hw:(decode v).indefinite):AnalyticAt ℝ marginA v:=by
  have hq:0<v.1.1:=hw.2.2.1
  have hA:0<v.2.1:=hw.1
  unfold marginA Params.R Params.xNull decode
  apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
theorem smooth_score (hw:High (decode v)):AnalyticAt ℝ valueS v:=by
  have hq:0<v.1.1:=hw.mode.2.2.1
  have hk:0<1-v.1.1:=sub_pos.mpr hw.mode.2.2.2
  have hA:0<v.2.1:=hw.mode.1
  have hb:0<(decode v).β:=(mul_pos (add_pos one_pos hw.mode.1) hw.bound.1.2.2.2).trans_le hw.bound.2.2.2
  have hf:AnalyticAt ℝ (fun w:Site=>(decode w).f (decode w).p) v:=by
    unfold Params.p Params.f Params.k decode;apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
  have ht:AnalyticAt ℝ (fun w:Site=>(decode w).θ) v:=by
    unfold Params.θ Params.k decode;apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
  have hg:AnalyticAt ℝ (fun w:Site=>(decode w).β) v:=by
    unfold Params.β Params.R Params.xNull decode;apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
  exact (ht.div hg hb.ne').sub hf

theorem smooth_finish (h:High (decode v)):AnalyticAt ℝ finish v:=by
  have hq:0<v.1.1:=h.mode.2.2.1
  have ha:0<v.2.1:=h.mode.1
  have hw:AnalyticAt ℝ weight v:=by
    unfold weight ChamberKeel.Z decode;apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
  have hx:AnalyticAt ℝ (fun w:Site=>w.2.1) v:=by apply ContDiffAt.analyticAt;fun_prop
  have hh:AnalyticAt ℝ edge v:=((smooth_margin h.mode).neg.div (hx.add hw)
    (add_pos ha (plus h).1).ne')
  unfold finish lane;apply ContDiffAt.analyticAt
  have hc:ContDiffAt ℝ ω edge v:=hh.contDiffAt
  have hd:ContDiffAt ℝ ω weight v:=hw.contDiffAt
  fun_prop
theorem weak_finish (h:(decode v).α=0) (k:High (decode v)):finish v=v:=by
  have he:edge v=0:=(mul_eq_zero.mp ((size k).trans h)).resolve_right (rated k).ne'
  rw [finish,he,begin]
theorem Blocked.value (hf:Blocked f) (hv:Label f v):0≤limitScore v:=by
  rcases eq_or_ne (limitScore v) 0 with he|he
  · exact he.ge
  obtain ⟨x,hx,hc⟩:=hf.contact hv.1 he hv.2
  have hs:0<Fade.score (decode (lane v x)):=sub_pos.mpr (hc.deep hf).1.2.2.2.2.2
  have hh:(decode (finish v)).β≤(decode (lane v x)).β:=by
    rw [finish,(changes ..).2,(changes ..).2]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hx.2.le (paid hv.1.well).le) _
  exact hs.le.trans (sub_le_sub_right (div_le_div_of_nonneg_left hv.1.well.bound.1.2.2.2.le hv.1.final.back hh) _)
end Chambers.Sct.Jump.Shoal.Keel