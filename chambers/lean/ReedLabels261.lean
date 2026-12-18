import ReedSill261

/-! If the chamber cannot reach the ordinary
    trace sheet, its initial regular members
    satisfy a closed focal inequality. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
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
theorem smooth_score (hw:Well (decode v)):AnalyticAt ℝ valueS v:=by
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

theorem Blocked.value (hf:Blocked f) (hv:Label f v):0≤valueS v:=by
  have hi:=hv.1
  have hj:=hv.2
  have hq:0<v.1.1:=hi.well.mode.2.2.1
  apply ge_of_tendsto ((smooth_score hi.well).continuousAt.tendsto.comp (rise v))
  filter_upwards [ordinary hi,(rise v).eventually hi.near,
    (rise v).eventually ((works hq).eventually (Duet.Hyper.near_join hj.target_mem))] with t hg hh hu
  obtain ⟨x,hx,he⟩:=hf.contact hh hg (hj.trans hu)
  have hs:0<valueS (lane (tilt v t) x):=sub_pos.mpr (he.deep hf).1.2.2.2.2.2
  refine hs.le.trans ?_
  let w:=tilt v t
  have ha:=hh.well.mode.1
  have ht:=hh.well.bound.1.2.2.2
  have hb:0<(decode w).β:=(mul_pos (add_pos one_pos ha) ht).trans hh.excess
  have hc:(decode w).β≤(decode (lane w x)).β:=by
    rw [shifted,One.Stable.Drive.shifted_β,ONE,mul_one]
    exact le_add_of_nonneg_right (div_nonneg hx.1.le (add_pos one_pos ha).le)
  exact sub_le_sub_right (div_le_div_of_nonneg_left ht.le hb hc) _

end Chambers.Sct.Jump.Reed
