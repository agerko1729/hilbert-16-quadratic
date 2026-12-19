import AscendValeInnerCore261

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

theorem true_sink (h : Mark p) (ha : Pin p (vertex p) a) :
    ∀ᶠ z in 𝓝 (code p),depth z<0 → (form z).field.eval (a z)=0 ∧ (form z).field.trace (a z)<0 := by
  obtain ⟨H⟩ := (point_trace h).sectionFlow
  have hh := (input_reg h.toArea.toIndex ha).continuousAt.tendsto
  rw [input_base ha] at hh
  have he := hh.eventually (Hopf.gap_zero H (point_trace h))
  have hw := lift h
  have hk := (scale_reg (H:=H) h ha).continuousAt.eventually_mem (Ioi_mem_nhds (scale_peak (H:=H) h ha))
  have hy : ContinuousAt (fun z : Patch => ((0:ℝ),z)) (code p) := by fun_prop
  filter_upwards [he,hw.eventually he,hw.eventually (bud_near h ha),ha.trueAt,hy.eventually hk] with z hg hh ht hz hk hd
  have heq : gap a H ((z,0),0)=0 := by
    obtain ⟨hu,hv⟩ := ht (cap_depth z 0)
    have he : input a (cap z 0)=anchor (form (cap z 0)) := Prod.ext rfl hv
    change Signed.gap H (Hopf.rad (input a (cap z 0)))=0
    rw [he] at hh ⊢
    rw [(hh ((evalu ..).symm.trans hu.zero)).2]
    simp [anchor,←trace,hu.weak]
  refine ⟨hz,?_⟩
  obtain ⟨hT,hg⟩ := hg ((evalu ..).symm.trans hz)
  have ho := divided (gap a H) (z,0) (depth z)
  rw [heq,zero_add] at ho
  have ht' : gap a H ((z,0),depth z)<0 := ho.trans_lt (mul_neg_of_neg_of_pos hd hk)
  change Signed.gap H (Hopf.rad (input a (cap z (depth z))))<0 at ht'
  rw [cap_back,hg,sub_neg,Real.exp_lt_one_iff] at ht'
  rw [trace]
  exact neg_of_div_neg_left (neg_of_mul_neg_left ht' hT.le) (by norm_num)

variable {F : Patch × ℝ → Patch}
theorem bright (h : Mark p) (ha : Pin p (vertex p) a)
    (h₅ : 5<Focused.strength p) (he : Hopf.first (model p) (vertex p)=0)
    (hF : ContDiffAt ℝ 1 F (code p,0)) (ho : ∀ z,F (z,0)=z)
    (hd : ∀ z t,depth (F (z,t))=depth z)
    (hr : 0<deriv (fun t=>Shelf.grade (form (F (code p,t)))) 0) :
    ∀ᶠ z : (ℝ × Patch) × ℝ in 𝓝 ((0,code p),0),
      Cross (form z.1.2) (a z.1.2) z.1.1 → 0<z.2 →
        0<δ (form (F (z.1.2,z.2))) (a (F (z.1.2,z.2))) z.1.1 := by
  obtain ⟨H⟩ := (point_trace h).sectionFlow
  let x : ℝ × Patch := (0,code p)
  let U : (ℝ × Patch) × ℝ → ℝ × Patch := fun z => (z.1.1,F (z.1.2,z.2))
  have ho' (z) : U (z,0)=z := by simp [U,ho]
  have hU : ContDiffAt ℝ 1 U (x,0) := by
    have hh : ContDiffAt ℝ 1 (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) (x,0) := by fun_prop
    exact contDiffAt_fst.fst.prodMk (hF.comp (f:=fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) (x,0) hh)
  have hT : ContDiffAt ℝ 1 (tuned a H) (U (x,0)) := by rw [ho'];exact tuned_reg h ha
  have hv : DifferentiableAt ℝ (fun t => F (code p,t)) 0 :=
    ((hF.comp (f:=fun t : ℝ => (code p,t)) 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num))
  have hi := tuned_rises h ha H h₅ he hv (ho _) (Eventually.of_forall fun t=>(hd ..).trans (depth_zero h)) hr
  have hs := signed_c₁ (b:=true) (hT.comp (x,0) hU) hi
  have hu : Tendsto U (𝓝 (x,0)) (𝓝 x) := by simpa only [ho'] using hU.continuousAt.tendsto
  have hc := formula h ha H h₅ he
  filter_upwards [hs,hu.eventually hc,continuousAt_fst.eventually hc] with z hs ha hb hy ht
  have hp := hy.ray.pos
  obtain ⟨hx,h₁⟩ := ha hp
  obtain ⟨hw,h₂⟩ := hb hp
  have hz : δ (form z.1.2) (a z.1.2) z.1.1=0 := sub_eq_zero.mpr hy.fix
  rw [hz,eq_comm,mul_eq_zero] at h₂
  have he := h₂.resolve_left (mul_pos hp hw).ne'
  have hl : tuned a H z.1<tuned a H (U z) := by
    simpa [signed,ho'] using hs ht
  have hm := mul_lt_mul_of_pos_left hl (sq_pos_of_pos hp)
  change 0<δ (form (U z).2) (a (U z).2) (U z).1
  rw [h₁,show depth (U z).2=depth z.1.2 from hd ..]
  exact mul_pos (mul_pos hp hx) (he.symm.trans_lt (add_lt_add_right hm _))

end Germ

end Chambers.Ascend.Basin.Vale
