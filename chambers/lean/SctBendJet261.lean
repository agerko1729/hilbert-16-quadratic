import SctBendFrame261

/-! In the moving frame the Lie comparison is
    the transport derivative of the cubic scalar
    minus the divergence times that scalar. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend.Data
open Chambers.Affine
variable (m : Data) (e : ℝ) {x : ℝ→Plane} {p : Plane} {t : ℝ}

theorem frame_diff (h : HasDerivAt x p t) : HasDerivAt (m.frame ∘ x) (m.frame p) t := by
  have hx : HasDerivAt (fun r=>(x r).1) p.1 t:=h.fst
  have hy : HasDerivAt (fun r=>(x r).2) p.2 t:=h.snd
  exact (((hx.const_mul _).add hy).const_mul _).prodMk (((hy.const_mul _).sub hx).const_mul _)
theorem turn_diff (h : HasDerivAt x p t) : HasDerivAt (m.turn ∘ x) (m.turn p) t := by
  have hx : HasDerivAt (fun r=>(x r).1) p.1 t:=h.fst
  have hy : HasDerivAt (fun r=>(x r).2) p.2 t:=h.snd
  exact ((((hx.const_mul _).add hy).const_mul _).add (hx.const_mul _)).prodMk
    ((((hy.const_mul _).sub hx).const_mul _).add (hy.const_mul _))

theorem djet (h : m.denom p≠0) :
    wedge (fderiv ℝ (m.jet e) p (m.W p)-m.DW p (m.jet e p)-m.rate p) (m.W p)=m.main p+e*m.extra p := by
  let x:=Flux.ray p (m.W p)
  have hx : x 0=p:=by simp [x,Flux.ray]
  have hp : HasDerivAt x (m.W p) 0 := Flux.ray_deriv ..
  have hd := ((m.smooth (e:=e) h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hx.symm
  have hc : Continuous m.denom := by unfold denom Q pole L;fun_prop
  have he : (fun t=>wedge (m.jet e (x t)) (m.W (x t))) =ᶠ[𝓝 0] m.J e ∘ x := by
    filter_upwards [(hc.continuousAt.comp hp.continuousAt).eventually_ne (show m.denom (x 0)≠0 by rwa [hx])] with t ht
    exact m.jet_id e ht
  have hq:= (Flux.wedge_rate hd (m.W_diff hp)).unique ((m.J_diff e hp).congr_of_eventuallyEq he)
  simp only [comp_apply,hx] at hq
  have hr:= m.trace p (m.jet e p) (m.W p)
  rw [m.jet_id e h] at hr
  rw [←m.calculate e p]
  unfold wedge FourCycles.wedge at *
  simp only [Prod.fst_sub,Prod.snd_sub]
  linear_combination hq-hr

theorem motion_smooth (h : m.denom (m.frame p)≠0) : ContDiffAt ℝ 1 (m.motion e) p := by
  have hu : ContDiff ℝ 1 m.unframe := by unfold unframe;fun_prop
  have hf : ContDiff ℝ 1 m.frame := by unfold frame;fun_prop
  have ht : ContDiff ℝ 1 m.turn := by unfold turn;fun_prop
  exact hu.contDiffAt.comp p (((m.smooth h).comp p hf.contDiffAt).sub ht.contDiffAt)

theorem frame_add (p q : Plane) : m.frame (p+q)=m.frame p+m.frame q := by ext <;> simp [frame] <;>ring
theorem frame_sub (p q : Plane) : m.frame (p-q)=m.frame p-m.frame q := by ext <;> simp [frame] <;>ring
theorem frame_det (p q : Plane) : wedge (m.frame p) (m.frame q)=m.c^2*(1+m.r^2)*wedge p q := by
  unfold frame wedge;ring
theorem DW_sub (u p q : Plane) : m.DW u (p-q)=m.DW u p-m.DW u q := by ext <;> simp [DW,DQ] <;>ring

variable {m}
theorem Basic.forward (h : m.Basic) (hp : m.denom (m.frame p)≠0) (u : Plane) :
    m.frame (fderiv ℝ (m.motion e) p u)=fderiv ℝ (m.jet e) (m.frame p) (m.frame u)-m.turn u := by
  let x:=Flux.ray p u
  have hx : x 0=p:=by simp [x,Flux.ray]
  have hz : HasDerivAt x u 0:=Flux.ray_deriv ..
  have hd:=((m.motion_smooth e hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hz hx.symm
  have hf:=((m.smooth (e:=e) hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (m.frame_diff hz) (by simp [hx])
  have he : m.frame ∘ (m.motion e ∘ x)=(m.jet e ∘ (m.frame ∘ x))-(m.turn ∘ x) :=
    funext fun _=>h.undo _
  have hm:=m.frame_diff hd
  rw [he] at hm
  exact hm.unique (hf.sub (m.turn_diff hz))

theorem Basic.component (h : m.Basic) (hp : m.denom (m.frame p)≠0) (z y : ℝ) :
    m.c^2*(1+m.r^2)*wedge (Cut.reaction (m.sec z) (m.motion e) (Cut.stage (m.back y)) p) (vel (m.sec z).W p)=
      m.main (m.frame p)+e*m.extra (m.frame p) := by
  rw [←frame_det,h.drive,←m.djet e hp]
  rw [Cut.stage_reaction,frame_add,frame_sub,h.transport z y,h.derivative,h.forward e hp,h.drive,
    show m.frame (m.motion e p)=m.jet e (m.frame p)-m.turn p from h.undo _,DW_sub]
  congr 1;abel
end Chambers.Sct.Bend.Data