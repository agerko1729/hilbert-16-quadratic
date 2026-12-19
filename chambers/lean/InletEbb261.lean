import InletFlux261

/-! Weak returns cannot be expanding on the side
    of a negative active trace. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Chambers.Sct.Inlet.Hit (Y Q Root)
variable {a:Sheet}
theorem sink_pos (h:a.Valid) (k:a.Inner) (hp:p∈a.strip) (hw:0<a.wall p) (ht:a.knotRate*a.σ 0<0):
    ContinuousAt a.sinkRate p ∧ 0≤a.sinkRate p ∧ (Q p≠0 → 0<a.sinkRate p):=by
  have hy:0<Y p:=(one_div_pos.mpr (one_pos.trans k.2.2)).trans hp.1
  have hj:=k.gaps hp
  have he:=mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hj.1 hj.2) hw
  have hd:=div_nonneg (mul_nonneg (a.kgain h k).le (sq_nonneg p.2)) hy.le
  refine ⟨?_,add_nonneg hd (div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ht.le (sq_nonneg _)) he.le),
    fun hQ=>add_pos_of_nonneg_of_pos hd (div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht (sq_pos_of_ne_zero hQ)) he)⟩
  have hu:=he.ne
  have hY:=hy.ne'
  have cy:Continuous Y:=by unfold Y;fun_prop
  have cj:Continuous (gap a.u):=by unfold gap;fun_prop
  have ck:Continuous (gap a.v):=by unfold gap;fun_prop
  have cw:Continuous a.wall:=by unfold wall;fun_prop
  unfold sinkRate Q;fun_prop
theorem sink_slope (h:a.Valid) (k:a.Inner) (ht:a.knotRate*a.σ 0<0) (hx:Root (a.F 0) x):Hit.slope (a.F 0,x)<0:=by
  obtain ⟨G,hG,hr⟩:=hx.orbit (a.mark _).1
  have hk:=(a.peg_polar (by linarith only [h.pos]) hG hr).1
  have hh:=k.wall (right_ne_zero_of_mul ht.ne) hG hk
  have hv:((field (a.F 0)).eval (peg x)).2=x:=by rw [field_eval,a.transverse];simp [peg]
  let S:=fun p=>Real.exp (a.entropy p)
  let b:=S (peg x)/x
  have hb:0<b:=div_pos (Real.exp_pos _) hx.radius
  have he:Hit.Favors (a.F 0) 0 x b:=by
    intro T z hz
    have hi (s:ℝ) (hs:s∈Icc 0 T):=hz.follows hG hr hs
    have hm (s:ℝ) (hs:s∈Icc 0 T):=k.strip hG hk (hi s hs)
    have hd (s:ℝ) (hs:s∈Icc 0 T):HasDerivAt (S ∘ z) (S (z s)*(tr (a.F 0) (z s)+a.sinkRate (z s))) s:=
      (a.dentropy h k (hm s hs) (hh _ (hi s hs)) (by rw [←field_eval];exact hz.ode s hs)).exp
    have hu (s:ℝ) (hs:s∈Icc 0 T):=sink_pos h k (hm s hs) (hh _ (hi s hs)) ht
    refine ⟨S ∘ z,fun u=>S (z u)*a.sinkRate (z u),?_,?_,?_,?_,?_,0,⟨le_rfl,hz.pos.le⟩,?_⟩
    · rw [comp_apply,hz.start,hv];exact (div_mul_cancel₀ _ hx.radius.ne').symm
    · simp [hz.start,hz.stop]
    · intro s hs
      apply (hd s hs).congr_deriv
      simp [vel,hom,FourCycles.wedge];ring
    · exact fun s hs=>((hd s hs).continuousAt.mul ((hu s hs).1.comp (hz.ode s hs).continuousAt)).continuousWithinAt
    · exact fun s hs=>mul_nonneg (Real.exp_pos _).le (hu s hs).2.1
    exact mul_pos (Real.exp_pos _) ((hu _ ⟨le_rfl,hz.pos.le⟩).2.2 (by rw [hz.start,Hit.upQ];exact hx.radius.ne'))
  have ha:=Hit.descent hx.1 (a.mark _).1 hx.2 (hx.radius.trans_eq hv.symm) he
  rw [show ((0:Coeff),b)=b • ((0:Coeff),(1:ℝ)) by simp,map_smul,smul_eq_mul] at ha
  exact neg_of_mul_neg_right ha hb.le
theorem strict_of_alone (h:a.Valid) (ha:∀p,vel (a.F 0) p=0 → 0≤tr (a.F 0) p → p=0):
    Fence.Strict (field (a.F 0)) 0:=by
  let g:=a.F 0
  have hF:=h.range 0
  let u:=hF.pushes.conjugacy
  have h₀:u.map 0=Chart.offset g:=by change act _ _+_=_;rw [act_zero,zero_add]
  have hc:ContDiff ℝ 3 u.map:=by change ContDiff ℝ 3 (fun v:Plane=>act _ v+_);unfold act;fun_prop
  apply Fence.Strict.pull u one_pos hc
  have he:=u.equilibrium ((field_eval _ _).trans (a.mark 0).1)
  have equ (p:Plane):tr (Chart.process g) (u.map p)=tr g p:=(hF.pushes.eigenvalues p).1
  have ht:0≤(field (Chart.process g)).trace (u.map 0):=by
    rw [field_trace,equ];exact (a.mark 0).2.1.ge
  have hs:Sct.alone (field (Chart.process g)) (u.map 0):=by
    intro n he _ ht
    obtain ⟨z,rfl⟩:=u.map.surjective n
    have hz:=u.symm.equilibrium he
    change (field g).eval (u.map.symm (u.map z))=0 at hz
    rw [Homeomorph.symm_apply_apply,field_eval] at hz
    rw [field_trace,equ] at ht
    rw [ha z hz ht]
  rw [h₀] at he ht hs ⊢
  dsimp only [g] at he ht hs ⊢
  rw [hF.spec] at he ht hs ⊢
  exact hF.positive.strict he hF.height ht hs
end Sheet
end Chambers.Sct.Inlet
