import AscendValeFactor261
import AscendValePivotZero261
import AscendFlatSheet261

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

namespace Germ
open FlatSheet (divided)

abbrev V := (Patch × ℝ) × ℝ
def origin (z : Patch) : V := ((z,0),0)
def F₀ (F : V → ℝ) (v : Patch × ℝ) := F (v,0)
def W (F : V → ℝ) := cut (cut (F₀ F) (fun _ => 0)) (fun _ => 0)
def M (F : V → ℝ) := cut F (fun _ => 0)
def D (F : V → ℝ) (v : V) := W F v.1/M F v

variable {x : Patch} {F : V → ℝ}

theorem W_coeff (a : Patch) (F : V → ℝ) :
    W F (a,0)=coeff 2 (fun r => F ((a,r),0)) := rfl

theorem factor (h : ∀ᶠ a in 𝓝 x, ∀ i<2, coeff i (fun r => F ((a,r),0))=0) :
    ∀ᶠ z in 𝓝 (origin x), F z=z.2*M F z+z.1.2^2*W F z.1 := by
  filter_upwards [((continuousAt_fst (p:=origin x)).fst).eventually h] with z hz
  obtain ⟨⟨a,r⟩,d⟩ := z
  have h₀ : F₀ F (a,0)=0 := hz 0 (by decide)
  have h₁ : cut (F₀ F) (fun _ => 0) (a,0)=0 := hz 1 (by decide)
  have hm := divided F (a,r) d
  have he := divided (F₀ F) a r
  have hf := divided (cut (F₀ F) (fun _ => 0)) a r
  rw [hf,h₁,h₀] at he
  change F ((a,r),d)=d*M F ((a,r),d)+r^2*W F (a,r)
  change F ((a,r),d)=F₀ F (a,r)+d*M F ((a,r),d) at hm
  rw [hm,he]
  unfold W;ring

theorem W_smooth (h : Smooth F (origin x)) : Smooth (W F) (x,0) := by
  have hz : Smooth (fun _ : Patch => (0:ℝ)) x := fun n => contDiffAt_const
  have hf : Smooth (F₀ F) (x,0) := fun n =>
    (h n).comp (x,0) (contDiffAt_id.prodMk contDiffAt_const)
  exact cut_smooth (cut_smooth hf hz rfl) hz rfl

theorem M_smooth (h : Smooth F (origin x)) : Smooth (M F) (origin x) :=
  cut_smooth h (fun _ => contDiffAt_const) rfl


def cap (u : Patch) (t : ℝ) : Patch := (u.1,u.2.1,u.2.2.1,ceiling (form u) u.2.1 u.2.2.1+t)
def coord (v : V) := cap v.1.1 v.2
def mark (z : ℝ × Patch) : V := ((z.2,z.1),depth z.2)

@[simp] theorem cap_depth (u : Patch) (t : ℝ) : depth (cap u t)=t := by
  change ceiling (form u) u.2.1 u.2.2.1+t-ceiling (form u) u.2.1 u.2.2.1=t
  ring
@[simp] theorem cap_back (u : Patch) : cap u (depth u)=u := by
  unfold cap depth height base
  change (u.1,u.2.1,u.2.2.1,ceiling (form u) u.2.1 u.2.2.1+(u.2.2.2-ceiling (form u) u.2.1 u.2.2.1))=u
  simp
theorem coord_start (h : Mark p) : coord (origin (code p))=code p := by
  change cap (code p) 0=_
  rw [←depth_zero h,cap_back]
theorem mark_start (h : Mark p) : mark (0,code p)=origin (code p) := by simp [mark,origin,depth_zero h]
theorem coord_reg (h : Index p) : AnalyticAt ℝ coord (origin (code p)) := by
  have hb : 1+2*(origin (code p)).1.1.1.1≠0 := h.bank.ne'
  apply ContDiffAt.analyticAt
  change ContDiffAt ℝ _ (fun z=>coord z) _
  simp only [coord,cap,ceiling,form,Params.t]
  fun_prop (disch:=assumption)
theorem mark_reg (h : Index p) : AnalyticAt ℝ mark (0,code p) := by
  have hb : 1+2*((0:ℝ),code p).2.1.1≠0 := h.bank.ne'
  apply ContDiffAt.analyticAt
  change ContDiffAt ℝ _ (fun z=>mark z) _
  simp only [mark,depth,height,base,ceiling,form,Params.t]
  fun_prop (disch:=assumption)

def args (a : Patch→Plane) (v : V) := (Hopf.data (input a (coord v)),v.1.2)
def gap (a : Patch→Plane) (H : Signed (field (model p)) (vertex p)) := Signed.gap H ∘ args a

theorem args_start (h : Mark p) (ha : Pin p (vertex p) a) :
    args a (origin (code p))=FourCycles.Confinement.origin (field (model p)) (vertex p) := by
  unfold args;rw [coord_start h,input_base ha];rfl
theorem args_reg (h : Mark p) (ha : Pin p (vertex p) a) :
    AnalyticAt ℝ (args a) (origin (code p)) := by
  have ht := (input_reg h.toArea.toIndex ha).comp_of_eq (coord_reg h.toArea.toIndex) (coord_start h)
  exact (Hopf.data_smooth.contDiffAt.analyticAt.comp ht).prod (analyticAt_snd.comp analyticAt_fst)
theorem gap_reg (h : Mark p) (ha : Pin p (vertex p) a) (H : Signed (field (model p)) (vertex p)) :
    Smooth (gap a H) (origin (code p)) := fun _ =>
  ((Signed.gap_analytic H).comp_of_eq (args_reg h ha) (args_start h ha)).contDiffAt

end Germ

end Chambers.Ascend.Basin.Vale
