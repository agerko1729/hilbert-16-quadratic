import AscendValeTotalCore261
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

namespace Germ
open FlatSheet (divided)

variable (a : Patch→Plane) (H : Signed (field (model p)) (vertex p))
def scale := M (gap a H) ∘ mark
def tuned := D (gap a H) ∘ mark
variable {a H}

theorem scale_peak (h : Mark p) (ha : Pin p (vertex p) a) : 0<scale a H (0,code p) := by
  unfold scale
  rw [Function.comp_apply,mark_start h]
  exact positive h ha H
theorem scale_reg (h : Mark p) (ha : Pin p (vertex p) a) : ContDiffAt ℝ 1 (scale a H) (0,code p) := by
  have ht := M_smooth (gap_reg h ha H) 1
  rw [←mark_start h] at ht
  exact ht.comp _ (mark_reg h.toArea.toIndex).contDiffAt
theorem tuned_reg (h : Mark p) (ha : Pin p (vertex p) a) : ContDiffAt ℝ 1 (tuned a H) (0,code p) := by
  have ht := W_smooth (gap_reg h ha H) 1
  have h₀ : (mark (0,code p)).1=(code p,0) := rfl
  rw [←h₀] at ht
  exact (ht.comp (f:=fun w=>(mark w).1) _ (mark_reg h.toArea.toIndex).contDiffAt.fst).div
    (scale_reg h ha) (scale_peak h ha).ne'

theorem physical (h : Mark p) (ha : Pin p (vertex p) a) (H : Signed (field (model p)) (vertex p)) :
    ∀ᶠ z : ℝ × Patch in 𝓝 (0,code p),0<z.1 →
      HasRay (form z.2).field (a z.2) z.1 ∧ δ (form z.2) (a z.2) z.1=z.1*gap a H (mark z) := by
  have ht := ((args_reg h ha).comp_of_eq (mark_reg h.toArea.toIndex) (mark_start h)).continuousAt.tendsto
  simp only [Function.comp_apply,mark_start h,args_start h ha] at ht
  filter_upwards [ht.eventually (FourCycles.Confinement.Hopf.hasRay H (point_trace h)),
    ht.eventually (Signed.physical H),continuousAt_snd.eventually ha.trueAt] with z hg hh he hv
  have h₀ : (field (model (form z.2))).eval (a z.2)=0 := by rw [model_field];exact he
  simp only [Function.comp_apply,args,coord,mark,cap_back,input,Hopf.data,FourCycles.Flow.field_coefficients] at hg hh
  have h₁ := hg h₀ hv
  have h₂ := hh hv h₀
  simpa only [gap,Function.comp_apply,args,coord,mark,cap_back,input,Hopf.data,FourCycles.Flow.field_coefficients,
    model_field,δ,FourCycles.Confinement.delta] using And.intro h₁ h₂

theorem formula (h : Mark p) (ha : Pin p (vertex p) a) (H : Signed (field (model p)) (vertex p))
    (h₅ : 5<Focused.strength p) (he : Hopf.first (model p) (vertex p)=0) :
    ∀ᶠ z : ℝ × Patch in 𝓝 (0,code p),0<z.1 → 0<scale a H z ∧
      δ (form z.2) (a z.2) z.1=z.1*scale a H z*(depth z.2+z.1^2*tuned a H z) := by
  have ht := factor ((jets h ha H h₅ he).mono fun _ h=>h.1)
  rw [←mark_start h] at ht
  filter_upwards [(mark_reg h.toArea.toIndex).continuousAt.eventually ht,
    (scale_reg h ha).continuousAt.eventually_mem (Ioi_mem_nhds (scale_peak (H:=H) h ha)),physical h ha H] with z hz hv hd h₀
  change 0<scale a H z at hv
  refine ⟨hv,?_⟩
  rw [(hd h₀).2,hz]
  change z.1*(depth z.2*scale a H z+z.1^2*W (gap a H) (mark z).1)=
    z.1*scale a H z*(depth z.2+z.1^2*(W (gap a H) (mark z).1/scale a H z))
  field_simp

theorem coeff_limit {F g v : ℝ → ℝ} {j k : ℝ} (hf : HasDerivAt F j 0) (hg : HasDerivAt g k 0)
    (hz : g 0=0) (hv : ContinuousAt v 0) (he : ∀ᶠ t in 𝓝 (0:ℝ), F t=g t*v t) : j=k*v 0 := by
  have hh : F 0=0 := by rw [he.self_of_nhds,hz,zero_mul]
  apply tendsto_nhds_unique hf.tendsto_slope_zero_right
  apply (hg.tendsto_slope_zero_right.mul (hv.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  simp [hh,hz,ht,mul_assoc]

theorem tuned_rises (h : Mark p) (ha : Pin p (vertex p) a) (H : Signed (field (model p)) (vertex p))
    (h₅ : 5<Focused.strength p) (he : Hopf.first (model p) (vertex p)=0)
    {Q : ℝ→Patch} (hQ : DifferentiableAt ℝ Q 0) (ho : Q 0=code p)
    (hd : ∀ᶠ s in 𝓝 (0:ℝ),depth (Q s)=0) (hr : 0<deriv (fun t=>Shelf.grade (form (Q t))) 0) :
    0<deriv (fun t=>tuned a H (0,Q t)) 0 := by
  let F := fun t=>tuned a H (0,Q t)
  let g := fun t=>Shelf.grade (form (Q t))
  let v := fun t=>small (form (Q t))/scale a H (0,Q t)
  have ht := hQ.continuousAt.tendsto
  rw [ho] at ht
  have hv := scale_reg (H:=H) h ha
  have hw := tuned_reg (H:=H) h ha
  have hp := scale_peak (H:=H) h ha
  rw [←ho] at hv hw hp
  have hq : DifferentiableAt ℝ (fun t=>((0:ℝ),Q t)) 0 := (differentiableAt_const _).prodMk hQ
  have hF : DifferentiableAt ℝ F 0 := (hw.differentiableAt (by norm_num)).comp (f:=fun t=>((0:ℝ),Q t)) 0 hq
  have hg : DifferentiableAt ℝ g 0 := differentiableAt_of_deriv_ne_zero hr.ne'
  have hz : g 0=0 := by unfold g;rw [ho,form_code];exact (grade_eq_zero h).mpr he
  have hc : ContinuousAt v 0 :=
    ((factors h).1.comp_of_eq hQ.continuousAt ho).div (hv.continuousAt.comp (f:=fun t=>((0:ℝ),Q t)) hq.continuousAt) hp.ne'
  have hj : ∀ᶠ t in 𝓝 (0:ℝ), F t=g t*v t := by
    filter_upwards [ht.eventually (jets h ha H h₅ he),hd] with t hj hd
    have hh : cap (Q t) 0=Q t := by rw [←hd,cap_back]
    change W (gap a H) (Q t,0)/scale a H (0,Q t)=_
    rw [hj.2,hh,mul_div_assoc]
  change 0<deriv F 0
  rw [coeff_limit hF.hasDerivAt hg.hasDerivAt hz hc hj]
  apply mul_pos hr (div_pos _ hp)
  rw [ho,form_code]
  unfold small
  exact div_pos (mul_pos (Hopf.pref_pos (anchor p) 2 (point_trace h)) h.range.1)
    (mul_pos (by norm_num) (pow_pos h.freq_pos _))

end Germ

end Chambers.Ascend.Basin.Vale
