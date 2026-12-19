import AscendValeFocal261
import AscendValePivotZero261
import AscendValeStep261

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

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

variable {f : Coeff} {b : Bool}
theorem rank (h : Mark p) (hs : Septic p) (ha : Pin p (vertex p) a) (B : Half H) :
    Function.Surjective (fderiv ℝ (scoreJet B a) (code p)) := by
  apply triangular
  intro i
  fin_cases i
  · exact zero_pivot h ha B
  · exact one_pivot h hs ha B
  exact two_pivot h hs ha B

abbrev Key := Patch × Sites 3
def fits (B : Half H) (a : Patch → Plane) (f : Coeff) (b : Bool) : Set Key :=
  {w | w.1∈dock f b ∧ w.2∈ordered 3 ∧ target B a w=0}
def stroll (p : Params) (s : ℝ) := mold p (s,0,0)

theorem stroll_start (h : Mark p) (hs : Septic p) : stroll p 0=code p := mold_base h hs.1
theorem stroll_reg (h : Mark p) (hs : Septic p) : AnalyticAt ℝ (stroll p) 0 :=
  (mold_reg h.toArea.toIndex (lip h hs.1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
theorem stroll_is (h : Mark p) (hs : Septic p) :
    ∀ᶠ s in 𝓝 (0:ℝ), Mark (form (stroll p s)) ∧ Septic (form (stroll p s)) := by
  have ht : Tendsto (fun t : ℝ => ((t,0,0):Base)) (𝓝 0) (𝓝 0) := continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually (mold_marks h hs.1)] with s hv
  obtain ⟨ha,he,hv⟩ := hv le_rfl le_rfl
  exact ⟨ha,(grade_eq_zero ha).mp he,by simpa only [stroll,mul_zero,add_zero,hs.2] using hv⟩

def sign (b : Bool) : ℝ := if b then 1 else -1
def stripLift (p : Params) (b : Bool) (w : Key × ℝ) : Key :=
  (w.1.1+(stroll p (sign b*w.2)-code p),w.1.2)

theorem strip_base (h : Mark p) (hs : Septic p) (z : Key) : stripLift p b (z,0)=z := by
  simp [stripLift,stroll_start h hs]

theorem strip_reg (h : Mark p) (hs : Septic p) : AnalyticAt ℝ (stripLift p b) ((code p,0),0) := by
  let y : Key × ℝ := ((code p,0),0)
  have hv : AnalyticAt ℝ (fun w : Key × ℝ=>sign b*w.2) y := analyticAt_const.mul analyticAt_snd
  have ht := (stroll_reg h hs).comp_of_eq hv (mul_zero _)
  exact ((analyticAt_fst.comp analyticAt_fst).add (ht.sub analyticAt_const)).prod (analyticAt_snd.comp analyticAt_fst)

theorem solution (h : Mark p) (hs : Septic p) (ha : Pin p (vertex p) a) (B : Half H) :
    ∃ F : Key × ℝ→Patch, F ((code p,0),0)=code p ∧ ContDiffAt ℝ 1 F ((code p,0),0) ∧
      (∀ᶠ z in 𝓝 (code p,0),target B a z=0 → F (z,0)=z.1) ∧
      (∀ᶠ s in 𝓝 (0:ℝ),F ((code p,0),s)=stroll p (sign b*s)) ∧
      (∀ᶠ z in 𝓝 ((code p,0),(0:ℝ)),target B a (F z,z.1.2)=0) := by
  obtain ⟨g,hg,hc,he⟩ := solve (target_smooth h ha B) (target_zero h hs ha B) (rank h hs ha B)
  let L := stripLift p b
  have ho : L ((code p,0),0)=(code p,0) := strip_base h hs _
  have hl : AnalyticAt ℝ L ((code p,0),0) := strip_reg h hs
  have hk := he
  rw [←ho] at hc he
  let F := g ∘ L
  refine ⟨F,by rw [show F _=g (L _) from rfl,ho,hg],hc.comp _ hl.contDiffAt,?_,?_,?_⟩
  · filter_upwards [hk] with z hz ht
    simpa only [F,Function.comp_apply,L,strip_base h hs] using hz.2 ht
  · have hw := stroll_is h hs
    have ht := septic_diag h ha B
    rw [←stroll_start h hs] at ht
    have hs' := (stroll_reg h hs).continuousAt.eventually ht
    have hv : Tendsto (fun s : ℝ=>sign b*s) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun s : ℝ=>sign b*s) by fun_prop).tendsto 0
    have hp : ContinuousAt (fun s : ℝ => (((code p,0):Key),s)) 0 := by fun_prop
    filter_upwards [hp.eventually (hl.continuousAt.eventually he),hv.eventually hw,hv.eventually hs'] with s he hw hs
    have hi : L ((code p,0),s)=(stroll p (sign b*s),0) := by simp [L,stripLift]
    change g (L ((code p,0),s))=_
    rw [hi] at he ⊢
    exact he.2 (hs hw.1 hw.2)
  filter_upwards [hl.continuousAt.eventually he] with z he using he.1

end Chambers.Ascend.Basin.Vale
