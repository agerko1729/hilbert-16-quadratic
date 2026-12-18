import CrowdInjectPush261
import WheelCompareOn261
/-! A guard about the marked equilibrium stays on the
positive side of the linear factor of the first component.
On that disk the added linear term turns outwards. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Inject
open Chambers.Affine Wheel SecPair.Base
variable (P : SecPair.Base) (c t : ℝ)
def tangent := t*(1-P.a)-P.r*rail P t
def factor := SpinL.ht (1-P.a) (P.u*P.r)
theorem component (p : Plane) : (vel (boost P c) p).1= -p.2*factor P p := by
  simp [vel,hom,boost,factor,SpinL.ht];ring
theorem equal_axis (p : Plane) (hp : p.2=0) : vel (raised P c t) p=vel (P.F t) p := by
  rw [raised,F,SaddleForm.vel_left,SaddleForm.vel_left,bare];simp [boost,vel,hom,hp]
theorem boundary (p : Plane) (hp : factor P p=0) :
    wedge (vel (raised P c t) p) (P.u*P.r,1-P.a)=
      tangent P t*P.u*(vel (boost P c) p).2 := by
  rw [raised,SaddleForm.vel_left]
  simp [act,B,wedge,tangent,rail,component,hp];ring
theorem signed (p : Plane) : wedge (vel (raised P c t) p) (vel (P.F t) p)=
    determinant (P.B t)*((1+P.u)*c*p.2^2*factor P p) := by
  rw [raised,F,SaddleForm.vel_left,SaddleForm.vel_left,bare,act_wedge]
  congr 1
  unfold wedge
  rw [component,component]
  simp [vel,hom,boost];ring

variable {P c t} {K : Set Plane} (w : Lobe P)
include w

theorem support (ht : tangent P t≠0) (g : Guard (raised P c t) K) (r : RegularRim (raised P c t) K) :
    ∀ p∈closure (inner K),0<factor P p := by
  have h : SpinL.clear (raised P c t) K (1-P.a) (P.u*P.r) := by
    intro p hp he
    have hn : p≠0 := by intro hz;simp [SpinL.ht,hz] at he
    rw [boundary P c t _ he]
    refine mul_ne_zero (mul_ne_zero ht w.up.ne') ?_
    intro hz
    have hh : vel (boost P c) p=0 := Prod.ext (by rw [component,show factor P p=0 from he,mul_zero];rfl) hz
    exact spin_move (r.strict g hp hn) (by rw [raised,SaddleForm.vel_left,hh,act_zero])
  exact h.support (by linarith only [w.up,w.radial]) g

theorem passage (hc : 0≤c) (ht : t∈Ioo 0 P.stop) (hn : tangent P t≠0)
    (hg : rate P c t∈(lifted w c).path.seen) : t∈w.path.seen := by
  obtain ⟨x,G,b⟩ := hg
  let f:=raised P c t
  let v:=rate P c t
  let k:=cost P c t
  let g:=(next P c).F v
  have ha : Pushes (lift P c) 0 f (k • g) := push w hc ht
  have hk : 0<k := cost_pos w hc ht
  have he := ha.eigenvalues 0
  simp only [act_zero,add_zero,smul_tr,smul_det] at he
  have htr : 0<tr f 0 := he.1 ▸ mul_pos hk ((lifted w c).path.trace _ b.ht)
  have hd : 0<det f 0 := he.2 ▸ mul_pos (sq_pos_of_pos hk) ((lifted w c).path.center _ b.ht)
  have hF : Node.Focus (jac f 0) := by
    rw [Node.Focus,trace_jac,determinant_jac,←he.1,←he.2]
    have hh : tr g 0^2<4*det g 0 := (lifted w c).path.focus _ b.ht
    linarith only [mul_lt_mul_of_pos_left hh (sq_pos_of_pos hk)]
  have hv : 0<(jac f 0).1.2 := by
    rw [show f=raised P c t from rfl,raised,Node.jac_left]
    simpa [jac,compose,act,B,boost,rail] using rail_pos w ht
  have hr : Rotor f := ⟨anchor ..,fun _ hp=>pos_of_mul_pos_right (hF.sign hp) hv.le⟩
  let a:=ha.conjugacy
  let q:=clockChange g k hk.ne'
  have ha' : a.map 0=0 := by change act _ 0+0=0;simp [act_zero]
  have hi : a.symm.map (q.map 0)=0 := a.map.symm_apply_eq.mpr ha'.symm
  have hG := a.symm.periodic (q.periodic b.periodic)
  have hm := FourCycles.Conjugacy.surrounds_map a.symm.map (FourCycles.Conjugacy.surrounds_map q.map b.marked)
  rw [hi] at hm
  let H:=a.symm.map '' (q.map '' G)
  have B : Guard f H := periodic_guard hr hd hG hm
  have hR := RegularRim.of_orbit hG
  have hx := support w hn B hR
  have cmp : Comparison (P.F t) f H := by
    intro p hp
    rw [show f=raised P c t from rfl,signed]
    exact mul_nonneg (w.norm _).le (mul_nonneg (mul_nonneg
      (mul_nonneg (add_pos one_pos w.up).le hc) (sq_nonneg _)) (hx p hp).le)
  have hz : ∀ p∈closure (inner H),vel (P.F t) p=0 → p=0 := by
    intro p hp hz
    by_contra hy
    have hh := congrArg Prod.fst ((w.fixed _ _).mp hz)
    rw [bare,component] at hh
    have he : p.2=0 := neg_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (hx _ hp).ne')
    exact spin_move (hR.strict B hp hy) ((equal_axis P c t _ he).trans hz)
  obtain ⟨J,hj,hm,_⟩ := B.produces htr ⟨(w.path.rotor _ ht).base,w.source_index _,w.path.trace _ ht⟩
    cmp hR (Zeros.finite (leading_of_good_infinity (w.infinity t).1) (w.unfolds t)) hz
  obtain ⟨y,hy⟩ := w.path.crossing ht hj hm
  exact ⟨y,J,hy⟩
end Chambers.Fence.Crowd.Inject
