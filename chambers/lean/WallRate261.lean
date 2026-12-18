import WallFrame261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
open Chambers.Affine
variable (p:Params) (z:ℝ)
def label (V:Plane→Plane) (x:Plane):=wedge (p.frame (V x)-p.row x) (p.F (p.frame x))=
    p.cube (p.frame x).1 (p.frame x).2
def cost:=p.g^2*determinant p.axis
def effect (V:Plane→Plane) (x:Plane):=Cut.reaction (p.base z) V (Cut.stage (p.dpoint z)) x
theorem lin_sub (x a b:Plane):p.lin x (a-b)=p.lin x a-p.lin x b:=by
  ext <;>simp [lin,leadD] <;>ring
variable {p} {V:Plane→Plane} {x:Plane}
theorem Seed.cost_pos (h:Seed p):0<p.cost:=mul_pos (sq_pos_of_pos h.gt) h.direct
theorem Seed.mark_rate (h:Seed p) (hv:DifferentiableAt ℝ V x) (he:∀ᶠ y in 𝓝 x,p.label V y):
    let u:=p.frame x
    let v:=vel (p.base z).W x
    wedge (p.g • (p.frame (fderiv ℝ V x v)-p.row v)) (p.F u)+
      wedge (p.frame (V x)-p.row x) (p.lin u (p.F u))=p.cubeD u.1 u.2 (p.F u).1 (p.F u).2:=by
  let u:=p.frame x
  let v:=vel (p.base z).W x
  let y:=Flux.ray x (p.g • v)
  have hy:HasDerivAt y (p.g • v) 0:=Flux.ray_deriv ..
  have h₀:y 0=x:=by simp [y,Flux.ray]
  let X:=fun t=>p.frame (y t)
  have hx:HasDerivAt X (p.F u) 0:=by
    apply (act_diff p.axis hy).congr_deriv
    rw [act_scale];exact (h.canon z x).symm
  have ht:=hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hy h₀.symm
  have hV:HasDerivAt (fun t=>p.frame (V (y t))-p.row (y t))
      (p.g • (p.frame (fderiv ℝ V x v)-p.row v)) 0:=by
    apply ((act_diff p.axis ht).sub (act_diff p.daxis hy)).congr_deriv
    rw [map_smul,act_scale,act_scale,smul_sub];rfl
  have hC:=p.cube_diff (a:=(p.F u).1) (b:=(p.F u).2) hx.fst hx.snd
  have hW:=Flux.wedge_rate hV (p.diff_F hx)
  have hs:Tendsto y (𝓝 0) (𝓝 x):=by rw [←h₀];exact hy.continuousAt
  have hh:=hW.unique (hC.congr_of_eventuallyEq (hs.eventually he))
  simpa only [X,h₀,FourCycles.wedge,wedge,u,v] using hh
theorem Track.frame_effect (h:Track p) (V:Plane→Plane) (x:Plane):
    let v:=vel (p.base z).W x
    p.g • p.frame (p.effect z V x)=p.G (p.frame x)-p.lin (p.frame x) (p.frame (V x)-p.row x)
      +p.g • (p.frame (fderiv ℝ V x v)-p.row v)-p.dg • p.frame v:=by
  dsimp only
  rw [lin_sub,h.toCore.toSeed.space z x (V x)]
  have hh:=h.move z x
  unfold effect frame
  rw [Cut.stage_reaction,Glide.derivative,sub_eq_add_neg,act_add,act_add,act_neg]
  unfold frame at hh
  rw [smul_add,smul_add,smul_neg,smul_sub]
  rw [smul_add] at hh
  linear_combination (norm:=abel) -hh
theorem Track.bill (h:Track p) (hv:DifferentiableAt ℝ V x) (he:∀ᶠ y in 𝓝 x,p.label V y):
    p.cost*wedge (p.effect z V x) (vel (p.base z).W x)=p.pay (p.frame x).1:=by
  let a:=p.frame x
  let v:=vel (p.base z).W x
  let b:=p.frame (V x)-p.row x
  let y:=p.g • (p.frame (fderiv ℝ V x v)-p.row v)
  have hd:wedge y (p.F a)+wedge b (p.lin a (p.F a))=p.cubeD a.1 a.2 (p.F a).1 (p.F a).2:=
    h.toCore.toSeed.mark_rate z hv he
  have ht:=p.lin_trace a b (p.F a)
  rw [show wedge b (p.F a)=p.cube a.1 a.2 from he.self_of_nhds] at ht
  have hu:=p.balance a.1 a.2
  change p.cubeD a.1 a.2 (p.F a).1 (p.F a).2-p.bell a.1 a.2*p.cube a.1 a.2-lead a.1 a.2*p.tang a.1 a.2=_ at hu
  have hw:p.F a=p.g • p.frame v:=h.toCore.toSeed.canon z x
  have hg:wedge (p.dg • p.frame v) (p.F a)=0:=by rw [hw];simp [wedge];ring
  have hm:wedge (p.G a) (p.F a)= -lead a.1 a.2*p.tang a.1 a.2:=by simp [G,F,wedge];ring
  have hc:p.cost*wedge (p.effect z V x) v=wedge (p.g • p.frame (p.effect z V x)) (p.F a):=by
    rw [hw,cost,mul_assoc,←act_wedge];simp [frame,wedge];ring
  rw [hc,h.frame_effect z V x]
  change wedge (p.G a-p.lin a b+y-p.dg • p.frame v) (p.F a)=p.pay a.1
  rw [show wedge (p.G a-p.lin a b+y-p.dg • p.frame v) (p.F a)=wedge (p.G a) (p.F a)-
    wedge (p.lin a b) (p.F a)+wedge y (p.F a)-wedge (p.dg • p.frame v) (p.F a) by simp [wedge];ring,hg,hm]
  linarith only [ht,hd,hu]
end Chambers.Sct.Hold.Wall.Params