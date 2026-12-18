import AscendFlatMargin261
import AscendFlatJet261

/-! At a weak quintic the trace-preserving shear lowers
the full normalized return at every small positive root,
uniformly in the margin. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.FlatSheet
open FourCycles (Params)
open FourCycles.Confinement (Signed)
open Bautin (model)
variable {p : Params} {m : Plane} {x R : ℝ}

def slide (v : Base) (t : ℝ) : Base := (v.1,v.2.1+t,v.2.2-v.1*t)
@[simp] theorem slide_zero (v : Base) : slide v 0=v := by simp [slide]
theorem slide_cont : Continuous (fun z : Base × ℝ => slide z.1 z.2) := by unfold slide;fun_prop
theorem slide_margin (p : Params) (v : Base) (t : ℝ) : height p (slide v t)=height p v := by
  unfold height slide ceiling;ring
theorem slide_axis (p : Params) (v : Base) (s t : ℝ) :
    coords p (raise (signs p v s) t)=slide v t := by
  unfold coords signs raise height sheetBase line ceiling slide
  ext <;> simp <;> ring
theorem slide_sheet (p : Params) (t : ℝ) (h : Focused p) :
    slide (base p) t=liftSheet p (line (axis p) t) := by
  unfold slide base liftSheet line axis
  rw [←h.ceiling_eq]
  unfold ceiling
  ext <;> simp <;> ring
theorem slide_tilt (v : Base) (t : ℝ) (ha : 0<v.1) (ht : 0<t) : tiltTo v (slide v t) :=
  ⟨rfl,lt_add_of_pos_right _ ht,sub_lt_self _ (mul_pos ha ht)⟩

namespace Mark
variable (a : Mark p) (H : Signed (field (model p)) (vertex p))
    (h₅ : Focused.strength p<5) (hz : Hopf.first (model p) (vertex p)=0)
include a h₅ hz

theorem drops :
    ∀ᶠ z in 𝓝 (origin (axis p),(0:ℝ)), 0<z.2 → 0<z.1.1.2 → a.gap H z.1=0 →
      a.gap H (raise z.1 z.2)<0 := by
  let F := a.gap H
  obtain ⟨h₁,h₂⟩ := a.first_down H h₅ hz
  have hh := lower (a.smooth H) (a.margin_positive H) h₁ h₂
  have hM := (M_smooth (a.smooth H) 1).continuousAt.eventually_mem (Ioi_mem_nhds (a.margin_positive H))
  have hf := factor ((a.jet_weak H h₅).mono fun _ h => h.1)
  have hk : ∀ᶠ z in 𝓝 (origin (axis p)), 0<M F z ∧ F z=M F z*(z.2+z.1.2^2*D F z) := by
    filter_upwards [hM,hf] with z hm he
    have hr : M F z≠0 := hm.ne'
    refine ⟨hm,?_⟩
    change F z=z.2*M F z+z.1.2^2*W F z.1 at he
    rw [he]
    unfold D
    field_simp
  have ht : Tendsto (fun z : V × ℝ => raise z.1 z.2) (𝓝 (origin (axis p),0)) (𝓝 (origin (axis p))) := by
    simpa using raise_cont.tendsto (origin (axis p),0)
  filter_upwards [hh,continuousAt_fst.eventually hk,ht.eventually hk] with z hd h₀ h₁ ht hr he
  change F _=0 at he
  rw [h₀.2,mul_eq_zero] at he
  have hv := he.resolve_left h₀.1.ne'
  change F _<0
  rw [h₁.2]
  apply mul_neg_of_pos_of_neg h₁.1
  change z.1.2+z.1.1.2^2*D F (raise z.1 z.2)<0
  exact (add_lt_add_right (mul_lt_mul_of_pos_left (hd ht) (sq_pos_of_pos hr)) _).trans_eq hv

theorem interior :
    ∀ᶠ z in 𝓝 (((0:ℝ),Ascend.base p),(0:ℝ)), 0<z.2 → 0<z.1.1 →
      FourCycles.Confinement.delta (fit p z.1.2).field (a.map z.1.2) z.1.1=0 →
      FourCycles.Confinement.delta (fit p (slide z.1.2 z.2)).field (a.map (slide z.1.2 z.2)) z.1.1<0 := by
  obtain ⟨H⟩ := (focus_trace a.focus).sectionFlow
  have ht := (signs_cont p).tendsto (0,Ascend.base p)
  have hc : Tendsto (fun z : Point × ℝ => signs p z.1.2 z.1.1)
      (𝓝 ((0,Ascend.base p),0)) (𝓝 (origin (axis p))) := by
    rw [←signs_eq a.focus]
    exact ht.comp continuousAt_fst
  have hv := hc.prodMk_nhds (continuousAt_snd (p:=((0,Ascend.base p),(0:ℝ))))
  have he := (raise_cont.tendsto _).comp hv
  simp only [Prod.fst,Prod.snd,raise_zero] at he
  filter_upwards [hc.eventually (a.physical H),he.eventually (a.physical H),
    hv.eventually (a.drops H h₅ hz)] with z h₀ h₁ hd ht hr hδ
  let v := signs p z.1.2 z.1.1
  have he₀ := (h₀ hr).2
  have he₁ := (h₁ hr).2
  simp only [Function.comp_apply,marks,slide_axis] at he₀ he₁
  change _=z.1.1*a.gap H v at he₀
  have hs : a.gap H v=0 := (mul_eq_zero.mp (he₀.symm.trans hδ)).resolve_left hr.ne'
  exact he₁.trans_lt (mul_neg_of_pos_of_neg hr (hd ht hr hs))

end Mark
end Chambers.Ascend.FlatSheet
