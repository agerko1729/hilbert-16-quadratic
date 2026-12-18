import AscendFlatSheet261
import AscendDualCorner261
import SitesPivot261

/-! The divided physical displacement in damping, forcing,
radius and trace-margin coordinates. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.FlatSheet
open FourCycles (Params)
open FourCycles.Confinement (Signed ZeroTrace HasRay)
open Bautin (model)
variable {p : Params}

def axis (p : Params) : Plane := (p.A,p.e)
def sheetBase (p : Params) (a : Plane) (d : ℝ) : Base := (a.1,a.2,ceiling p a.1 a.2+d)
def coords (p : Params) (v : V) := sheetBase p v.1.1 v.2
def signs (p : Params) (v : Base) (r : ℝ) : V := (((v.1,v.2.1),r),height p v)

theorem marks (p : Params) (v : Base) (r : ℝ) : coords p (signs p v r)=v := by
  simp [signs,coords,sheetBase,height]
theorem weak_eq (p : Params) (a : Plane) : sheetBase p a 0=liftSheet p a := by
  simp [sheetBase,liftSheet]
theorem base_eq (hf : Focused p) : sheetBase p (axis p) 0=base p := by
  simp [sheetBase,axis,hf.ceiling_eq,base]
theorem coord_eq (hf : Focused p) : coords p (origin (axis p))=base p := base_eq hf
theorem signs_eq (hf : Focused p) : signs p (base p) 0=origin (axis p) := by
  simp [signs,base,height,hf.ceiling_eq,origin,axis]
theorem coord_reg (p : Params) : ContDiff ℝ ω (coords p) := by
  unfold coords sheetBase ceiling;fun_prop
theorem signs_cont (p : Params) : Continuous (fun z : Point => signs p z.2 z.1) := by
  unfold signs height ceiling;fun_prop

structure Mark (p : Params) where
  focus : Focused p
  range : LargerSide p
  map : Base → Plane
  base : map (base p)=vertex p
  analytic : AnalyticAt ℝ map (Ascend.base p)
  zero : ∀ᶠ v in 𝓝 (Ascend.base p), (fit p v).field.eval (map v)=0
  single : ∀ᶠ z in 𝓝 (Ascend.base p,vertex p), (fit p z.1).field.eval z.2=0 → map z.1=z.2

theorem exists_mark (hf : Focused p) (hp : LargerSide p) : Nonempty (Mark p) := by
  obtain ⟨a,ha,hb,hc,hd⟩ := branch (p:=p) (v:=base p) hp.hp.2.2.2 hp.pos hf.zero hf.positive
  exact ⟨⟨hf,hp,a,ha,hb,hc,hd⟩⟩

theorem focus_trace (hf : Focused p) : ZeroTrace (field (model p)) (vertex p) := by
  rw [model_field]
  exact ⟨hf.weak,hf.positive⟩

namespace Mark
variable (a : Mark p) (H : Signed (field (model p)) (vertex p))
def site (v : V) := (model (fit p (coords p v)),a.map (coords p v))
def args (v : V) := (Chambers.Hopf.data (a.site v),v.1.2)
def gap (v : V) := Signed.gap H (a.args v)

theorem site_base : a.site (origin (axis p))=(model p,vertex p) := by
  rw [site,coord_eq a.focus,original,a.base]
theorem args_base : a.args (origin (axis p))=FourCycles.Confinement.origin (field (model p)) (vertex p) := by
  rw [args,a.site_base];rfl

theorem site_cont : ContinuousAt a.site (origin (axis p)) := by
  have hb := a.analytic.continuousAt
  rw [←coord_eq a.focus] at hb
  exact (((fit_cont p).continuousAt.prodMk hb).comp (coord_reg p).continuous.continuousAt)
theorem site_tends : Tendsto a.site (𝓝 (origin (axis p))) (𝓝 (model p,vertex p)) :=
  a.site_base ▸ a.site_cont.tendsto

theorem args_reg : AnalyticAt ℝ a.args (origin (axis p)) := by
  have ha := a.analytic
  rw [←coord_eq a.focus] at ha
  have hd : AnalyticAt ℝ (fun z : V => FourCycles.Flow.coefficients (fit p (coords p z)).field)
      (origin (axis p)) := ((fit_reg p).comp (coord_reg p)).contDiffAt.analyticAt
  have he : a.args=(fun z => ((FourCycles.Flow.coefficients (fit p (coords p z)).field,
      a.map (coords p z)),z.1.2)) := by funext v;simp [args,site,Chambers.Hopf.data,model_field]
  rw [he]
  exact (hd.prod (ha.comp (coord_reg p).contDiffAt.analyticAt)).prod (analyticAt_snd.comp analyticAt_fst)

theorem smooth : RootsChart.Smooth (a.gap H) (origin (axis p)) := by
  have hv := Signed.gap_analytic H
  rw [←a.args_base] at hv
  exact fun n => (hv.comp a.args_reg).contDiffAt

theorem at_mark : ∀ᶠ v in 𝓝 (origin (axis p)), vel (a.site v).1 (a.site v).2=0 := by
  have ht := a.zero
  rw [←coord_eq a.focus] at ht
  filter_upwards [(coord_reg p).continuous.continuousAt.eventually ht] with v hv
  exact (evalu _ _).symm.trans hv

theorem physical : ∀ᶠ v in 𝓝 (origin (axis p)), 0<v.1.2 →
    HasRay (fit p (coords p v)).field (a.map (coords p v)) v.1.2 ∧
      FourCycles.Confinement.delta (fit p (coords p v)).field (a.map (coords p v)) v.1.2=v.1.2*a.gap H v := by
  have ht := a.args_reg.continuousAt.tendsto
  rw [a.args_base] at ht
  filter_upwards [ht.eventually (FourCycles.Confinement.Hopf.hasRay H (focus_trace a.focus)),
    ht.eventually (Signed.physical H),a.at_mark] with v hg hh he hv
  have h₀ := (field_eval _ _).trans he
  simp only [args,Chambers.Hopf.data,FourCycles.Flow.field_coefficients] at hg hh
  have h₁ := hg h₀ hv
  have h₂ := hh hv h₀
  simpa only [site,args,Chambers.Hopf.data,FourCycles.Flow.field_coefficients,model_field,gap,FourCycles.Confinement.delta]
    using And.intro h₁ h₂

theorem sheet_mark : ∀ᶠ v in 𝓝 (axis p), Focused (sheet p v) ∧
    a.map (liftSheet p v)=vertex (sheet p v) := by
  have hc := (lift_continuous p).continuousAt (x:=axis p)
  have hv : ContinuousAt (fun v : Plane => vertex (sheet p v)) (axis p) := by
    change ContinuousAt (fun v : Plane => (-p.t,v.1)) (axis p)
    fun_prop
  have he : liftSheet p (axis p)=Ascend.base p := (weak_eq _ _).symm.trans (base_eq a.focus)
  have hh : sheet p (axis p)=p := a.focus.sheet_eq
  have ht := (hc.prodMk hv).tendsto
  rw [he,hh] at ht
  filter_upwards [ht.eventually a.single,a.focus.wide_sheet a.range] with v hi hj
  exact ⟨hj.2,hi hj.2.zero⟩

end Mark
end Chambers.Ascend.FlatSheet
