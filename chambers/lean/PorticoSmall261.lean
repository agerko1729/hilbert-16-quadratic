import PorticoAligned261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open FourCycles (rayReturn)
open FourCycles.Confinement (Signed ZeroTrace LyapOrder HasRay freq)
open FourCycles.Focus.General (mode D4 order F4)
namespace Data
variable {u:Data}
theorem modal:mode (field (model u)) 0=⟨a u,b u,c u,d u,-2*a u,(1-b u)/2⟩:=by
  let f:=field (model u)
  have hh:freq f 0=1:=by rw [freq,field_det,det0,Real.sqrt_one]
  have hr:FourCycles.Focus.General.R f 0=0:=by simp [FourCycles.Focus.General.R,f,field,model,FourCycles.Poly.dx]
  have hb:FourCycles.Focus.General.K f 0=1:=by
    rw [FourCycles.Focus.General.K,hh];simp [f,field,model,FourCycles.Poly.dx]
  change mode f 0=_
  unfold FourCycles.Focus.General.mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,FourCycles.Focus.General.frame,hr,hb]
  simp [FourCycles.Focus.General.original,f,field,model];ring_nf;simp
theorem first:Hopf.first (model u) 0=score u:=by rw [Hopf.first,modal,FourCycles.Focus.General.D4_formula];unfold score;dsimp;ring
end Data
lemma light (hg:vel f 0=0) (h:ZeroTrace (field f) 0) (hp:0<Hopf.first f 0) (hy:0<y):
    ∀ᶠr in 𝓝[>] (0:ℝ),HasRay (field f) 0 r ∧ r<ret f r ∧ ret f r<y:=by
  let A:=mode (field f) 0
  have hn:D4 A≠0:=right_ne_zero_of_mul hp.ne'
  let P:LyapOrder (field f) 0 2:=order h (F4 A) hn
  have hC:0<P.c:=by
    change 0<freq (field f) 0 / freq (field f) 0 ^ 2 * D4 A
    have ha:0<D4 A:=pos_of_mul_pos_right hp (by norm_num)
    have:=h.wpos;positivity
  obtain ⟨H⟩:=h.sectionFlow
  let v:=fun x:ℝ=>((FourCycles.Flow.coefficients (field f),(0:Plane)),x)
  have ht:Continuous v:=by unfold v;fun_prop
  have hd:=((ht.tendsto 0).eventually (Signed.physical H)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  have hc:ContinuousAt (fun r=>r+r*Signed.gap H (v r)) 0:=
    continuousAt_id.add (continuousAt_id.mul ((Signed.gap_analytic H).continuousAt.comp_of_eq ht.continuousAt rfl))
  have hi:∀ᶠr in 𝓝 (0:ℝ),r+r*Signed.gap H (v r)<y:=hc.eventually_lt_const (by simp [hy])
  have ha:=((ht.tendsto 0).eventually (FourCycles.Confinement.Hopf.hasRay H h)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [FourCycles.Confinement.Hopf.outer_sign P h H,hd,ha,hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hv hd ha hi hp
  simp only [v,FourCycles.Flow.field_coefficients] at hd ha
  have hh:=hd hp ((field_eval _ _).trans hg)
  have he:ret f r-r=r*Signed.gap H (v r):=hh
  refine ⟨ha ((field_eval _ _).trans hg) hp,sub_pos.mp (he.symm ▸ mul_pos hp (pos_of_mul_pos_left hv hC.le)),?_⟩
  linarith only [hi,he]
theorem lit (h:Guard f K) (ht:tr f 0=0) (hd:0<det f 0) (hp:0<Hopf.first f 0):Spark f K:=by
  have he:Continuous peg:=by unfold peg Wheel.Wash.peg;fun_prop
  have hu:∀ᶠx in 𝓝 (0:ℝ),peg x∈inner K:=(he.tendsto 0).eventually ((inner_open h.finiteSize.isClosed).mem_nhds h.origin)
  obtain ⟨y,hy,hu⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (hu.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨x,hx,hh,hv⟩:=(light h.base (Hopf.zeroTrace ht hd) hp hy).exists
  exact ⟨x,y,hx,hh,hv,hu⟩
end Chambers.Portico
