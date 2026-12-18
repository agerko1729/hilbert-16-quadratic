import AscendEachCold261
import AscendEachJet261
import AscendTerraceSmall261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

namespace Glow
open FlatSheet.Mark (pivot args' args_good)
open FlatSheet (axis)
variable (b : FlatSheet.Mark p) (H : Signed (field (model p)) (vertex p)) {w : Point}

def C := FlatSheet.M (b.gap H) ∘ args' p
def B := FlatSheet.D (b.gap H) ∘ args' p
def Z (z : Point) := height p z.2+z.1^2*B b H z
def T (z : Point) := 2*B b H z+z.1*col (B b H) rad z

theorem bridge (h : Alert x p) : Mark p b.map := by
  let k := pure_well b.range h.pure b.focus.zero b.range.pos
  refine ⟨⟨b.base.symm ▸ k,h.pure,h.project.1⟩,b.analytic,?_⟩
  have hh : 0<(b.map (base p)).2 := by rw [b.base];exact b.range.pos
  filter_upwards [b.zero,b.analytic.continuousAt.snd.eventually_mem (Ioi_mem_nhds hh),
    h.support,continuousAt_fst.eventually_mem (Ioi_mem_nhds b.range.pos)] with v hv hh hs hy
  exact pure_well (larger_fit b.range hy) hs.pure hv hh

theorem positive : 0<C b H (pivot p) := by rw [C,Function.comp_apply,b.args_zero];exact b.margin_positive H

theorem C_reg : ContDiffAt ℝ 2 (C b H) (pivot p) := by
  have h := FlatSheet.M_smooth (b.smooth H) 2
  rw [←b.args_zero] at h
  exact h.comp _ args_good.contDiffAt

theorem B_reg : ContDiffAt ℝ 2 (B b H) (pivot p) := by
  have h := FlatSheet.W_smooth (b.smooth H) 2
  have he : (args' p (pivot p)).1=(FlatSheet.axis p,0) := rfl
  rw [←he] at h
  exact (h.comp (f:=fun w=>(args' p w).1) _ args_good.contDiffAt.fst).div (C_reg b H) (positive b H).ne'

theorem T_reg : ContDiffAt ℝ 1 (T b H) (pivot p) := by
  have hd := B_reg b H
  exact (contDiffAt_const.mul (hd.of_le (by norm_num))).add (contDiffAt_fst.mul
    ((hd.fderiv_right (by norm_num)).clm_apply contDiffAt_const))

theorem formula : ∀ᶠz in 𝓝 (pivot p),b.scaled H z=C b H z*Z b H z := by
  have hp := FlatSheet.factor ((b.jet_all H).mono fun _ h=>h.1)
  rw [←b.args_zero] at hp
  filter_upwards [(args_good (p:=p)).continuousAt.eventually hp,
    (C_reg b H).continuousAt.eventually_mem (Ioi_mem_nhds (positive b H))] with z hz hm
  change b.scaled H z=height p z.2*C b H z+z.1^2*FlatSheet.W (b.gap H) (args' p z).1 at hz
  rw [hz]
  change _=C b H z*(height p z.2+z.1^2*(FlatSheet.W (b.gap H) (args' p z).1/C b H z))
  change 0<C b H z at hm
  field_simp [hm.ne']

theorem physical : ∀ᶠ z in 𝓝 (pivot p), 0<z.1 → HasRay (fit p z.2).field (b.map z.2) z.1 ∧
    gapD p b.map z=z.1*b.scaled H z := by
  have hp := b.physical H
  rw [←b.args_zero] at hp
  filter_upwards [(args_good (p:=p)).continuousAt.eventually hp] with z hz hh
  change 0<(args' p z).1.2 at hh
  have hs := hz hh
  simp only [args',FlatSheet.marks] at hs
  exact hs

theorem Z_rate (h : DifferentiableAt ℝ (B b H) w) :
    HasDerivAt (fun t=>Z b H (t,w.2)) (w.1*T b H w) w.1 := by
  have hm : HasDerivAt (fun t=>B b H (t,w.2)) (col (B b H) rad w) w.1 :=
    h.hasFDerivAt.comp_hasDerivAt_of_eq w.1 ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ w.2)) rfl
  apply ((((hasDerivAt_id' _).fun_pow 2).fun_mul hm).const_add (height p w.2)).congr_deriv
  unfold T;ring

structure Test (z : Point) : Prop where
  scale : 0<C b H z
  scaled : b.scaled H z=C b H z*Z b H z
  rate : HasDerivAt (fun t=>Z b H (t,z.2)) (z.1*T b H z) z.1
  hit : 0<z.1 → HasRay (fit p z.2).field (b.map z.2) z.1 ∧ gapD p b.map z=z.1*b.scaled H z
  root : Cross (fit p z.2) (b.map z.2) z.1 → Z b H z=0 ∧
    deriv (D (fit p z.2) (b.map z.2)) z.1=z.1^2*C b H z*T b H z

theorem test : ∀ᶠ z in 𝓝 (pivot p),Test b H z := by
  have hk := (C_reg b H).continuousAt.eventually_mem (Ioi_mem_nhds (positive b H))
  filter_upwards [hk,(C_reg b H).eventually (by simp),(B_reg b H).eventually (by simp),
    (formula b H).eventually_nhds,(physical b H).eventually_nhds] with z hk hc hb he hp
  let hh := Z_rate b H (hb.differentiableAt (by norm_num))
  refine ⟨hk,he.self_of_nhds,hh,hp.self_of_nhds,?_⟩
  intro hs
  have hy := hs.ray.pos
  let u := fun t:ℝ=>(t,z.2)
  have hu : DifferentiableAt ℝ u z.1 := by unfold u;fun_prop
  have hf : D (fit p z.2) (b.map z.2) =ᶠ[𝓝 z.1] (fun t=>t*C b H (u t)*Z b H (u t)) := by
    filter_upwards [hu.continuousAt.eventually he,hu.continuousAt.eventually hp,Ioi_mem_nhds hy] with t he hp ht
    change gapD p b.map (u t)=_
    rw [(hp ht).2,he,mul_assoc]
  have hz : Z b H z=0 := (mul_eq_zero.mp (hf.self_of_nhds.symm.trans (sub_eq_zero.mpr hs.fix))).resolve_left
    (mul_pos hy hk).ne'
  refine ⟨hz,?_⟩
  have hC := (hc.differentiableAt (by norm_num)).comp z.1 hu
  have he := (((hasDerivAt_id' _).fun_mul hC.hasDerivAt).fun_mul hh).congr_of_eventuallyEq hf
  rw [he.deriv]
  simp only [u,Function.comp_apply,Prod.mk.eta,hz,mul_zero,zero_add];ring

end Glow

end Chambers.Ascend.Duets.OneEach
