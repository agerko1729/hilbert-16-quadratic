import PorticoRadian261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Rock.Marina (Claim Sharp)
open Offset (Raw)
open Ascend (LeastSide)
open Ascend.Basin (code)
open Sct.Jump (F)
variable {u:Raw} {m:Plane}
def Ally (f:Coeff):=Known f ∨ Tie f
def Aligning (f g:Coeff):=∃ᶠk in 𝓝 g,JoinedIn U (-f) k ∧ Hinge.Same g k
lemma transfer (w:(Tests.chart u).Roots) (hn:0<w.change.scale)
    (hf:∃ᶠg in 𝓝 u.make,∃R:Raw,R.make=g ∧ JoinedIn U (-f) g):Sct.Jump.Close (-f) (code w.params):=by
  have hb:0<u.B:=pos_of_mul_pos_left (inv_pos.mp hn) w.hs.le
  have hg:(1+2*u.q)*u.g=u.B*w.s*w.r:=w.prod
  have hi:0<u.N:=by unfold Raw.N;rw [mul_assoc,hg];exact mul_pos hb (mul_pos (mul_pos hb w.hs) w.hr)
  have hc:Continuous (fun g:Coeff=>g 4*(1+2*g 3)*g 6):=by fun_prop
  obtain ⟨h₁,h₂⟩:=Quay.site_info w
  rw [←h₂];apply h₁.tendsto.frequently
  refine (hf.and_eventually (((hc.tendsto u.make).eventually_const_lt hi).and
    (((continuous_apply 4).tendsto u.make).eventually_const_lt hb))).mono ?_
  rintro g ⟨⟨k,rfl,hk⟩,hg,hb⟩
  obtain ⟨r⟩:=Tests.roots (show 0<k.N from hg)
  rw [(Quay.site_info r).2]
  exact hk.trans (Ascend.directed_model r (inv_pos.mpr (mul_pos hb r.hs)) hk.target_mem)
lemma from_sink (h:Claim u.make m) (hy:0<m.2) (ht:tr u.make m<0) (he:Sharp u.q u.B u.C)
    (ho:Solo f) (hf:∃ᶠg in 𝓝 u.make,∃R:Raw,R.make=g ∧ JoinedIn U (-f) g):Ally f:=by
  obtain ⟨w,hn,_⟩:=judge_sink h hy ht he
  have ha:0<(act (Ascend.matrix w) m+0).2:=by rw [Ascend.mat];exact Tests.Roots.mot w hy
  have hp:LeastSide w.params:=⟨div_pos w.hr w.hs,he.1,he.2.1,Ascend.least_strict w he.1 he.2.1 he.2.2.1⟩
  have k:=h.move w.change.nz (Ascend.push_model w)
  have hi:=((Ascend.push_model w).eigenvalues m).1
  rw [smul_tr] at hi
  have hk:Corners.Room (Bautin.model w.params) (act (Ascend.matrix w) m+0):=
    ⟨Corners.ChamberTag hp.right (div_pos he.pos (sq_pos_of_ne_zero he.2.2.2)) rfl rfl rfl,
      (field_eval ..).symm.trans k.1.1,(FourCycles.good_det k.1).trans_eq (field_det ..)⟩
  obtain ⟨v,hv⟩:=Quay.from_neutral ho hp ha ((Ascend.trace ..).trans_lt (hi.trans_lt (mul_neg_of_pos_of_neg hn ht)))
    hk k.2.2.1 (transfer w hn hf)
  exact harbor hv
namespace Compass
lemma Threat.ally (h:Threat g) (ho:Solo f) (hf:Aligning f g):Ally f:=by
  obtain ⟨⟨M,hm,he⟩,h₁,h₂,h₃,h₄⟩:=h
  have hG:=leading_of_good_infinity h₁.inf
  let b:=Rock.loose (read g M)
  obtain ⟨A,v,hg,hd⟩:=hm.unshift hG he.1
  have hs:Hinge.Direct b.make (act A 0+v):=direct_push h₂ hg hd
  have hr:Pushes A v ((1:ℝ) • g) b.make:=by rw [one_smul];exact hg
  apply from_sink (h₃.move one_ne_zero hr)
    (Hinge.Aligned.height (fun q hn _=>hs _ hn)) ((hg.eigenvalues 0).1.trans_lt h₄) he.2 ho
  let N:=inv (basis g M)
  have hN:0<determinant N:=det_inv_pos (hm.regular hG).2
  let L:=change N 0
  have hL (a:Coeff):Pushes N 0 a (L a):=change_spec _ _ _ hN.ne'
  have hC:Continuous L:=change_cont continuous_const continuous_const continuous_id (fun _=>hN.ne')
  have hi:Continuous (fun k:Coeff=>(Rock.loose k).make):=by
    apply continuous_pi;intro i;fin_cases i <;>simp [Rock.loose,Raw.make,vel,hom] <;>fun_prop
  apply ((hi.comp hC).tendsto g).frequently
  refine hf.mono ?_
  rintro k ⟨hk,hq⟩
  have hh:Hinge.Same (read g M) (L k):=hq.push (hL g) (hL k)
  have ht:Rock.Flat (L k):=by
    obtain ⟨_,_,_,ha,hb,hc⟩:=hh.coeffs
    unfold Rock.Flat;rw [←ha,←hb,←hc];exact he.1
  have hj:=hk.trans ((hL k).joined hN hk.target_mem)
  exact ⟨_,rfl,hj.trans ((Rock.extract ht).joined id_pos hj.target_mem)⟩
end Compass
end Chambers.Portico
