import HingeRoof261
import HingeRise261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {c:ℝ}
open FourCycles Confinement One.Stable Ascend
open Tests (Ceiling)
theorem Safe.push (hs:Safe f m) (h:Pushes M u f g) (hd:0<determinant M):Safe g (act M m+u):=by
  obtain ⟨hl,ht,ha,z,hz⟩:=hs
  exact ⟨Map.low ⟨_,_,h,hd⟩ hl,ht.trans_eq (h.eigenvalues m).1.symm,ha.push h hd,_,hz.push h hd⟩
theorem Safe.grip (hs:Safe f 0) (ha:ang f (1,0)=0) (hn:¬neutral f) (hc:2≤(sizes f 0).2):f∈U:=by
  have ht:=hs.2.1
  have hg:=(disk_marks _).subset_good (mark hc)
  have hr:Corners.Room f 0:=⟨hs.1,(field_eval ..).symm.trans hg.1,(good_det hg).trans_eq (field_det ..)⟩
  have hp:0<(jac f 0).1.2:=by simpa [spin,Affine.wedge,act] using hs.2.2.1 _ (by simp) ha
  have hb:Wheel.Rotor f:=⟨hr.zero,fun _ hu=>pos_of_mul_pos_right ((Wheel.Wash.focus hg).sign hu) hp.le⟩
  have he:Tendsto (fun d:ℝ=>(Wheel.bias f d,(0:Plane))) (𝓝 0) (𝓝 (f,0)):=by
    simpa only [Wheel.bias_zero] using ((Wheel.bias_cont f).tendsto 0).prodMk_nhds tendsto_const_nhds
  obtain ⟨u⟩:=Rock.grip hg ((field_T ..).trans ha) ((field_trace ..).trans_gt ht) hn (le_antisymm hs.ceiling hc)
  have hk:=Rock.shield hr hb u ((he.eventually hs.near).mono (fun _ h=>h.ceiling))
  exact (regular_iff _).mpr (fun e=>e.elim (hr.nobad ht.ne') (fun e=>e.elim hr.inf (fun e=>e.elim hn hk)))
theorem centerFrame (hl:leadingTag f= -2) (m:Plane):
    ∃ M u g,Pushes M u f g ∧ 0<determinant M ∧ act M m+u=0 ∧ ang g (1,0)=0:=by
  obtain ⟨M,hm,he⟩:=Frames.normalize (SaddleForm.infinity_good hl)
  let a:=change M 0 f
  have ha:ang a (1,0)=0:=by simpa [ang,hom] using he.1
  have h:=change_spec M 0 f hm.ne'
  have hs:=change_spec M (-act M m) f hm.ne'
  have key:=h.angular (act (inv M) (1,0))
  rw [act_inv _ _ hm.ne',ha] at key
  refine ⟨_,_,_,hs,hm,add_neg_cancel _,?_⟩
  exact (congrArg _ (act_inv M (1,0) hm.ne')).symm.trans ((hs.angular _).trans key.symm)
theorem Safe.reg (hs:Safe f m) (hn:¬neutral f) (hc:2≤(sizes f m).2):f∈U:=by
  obtain ⟨M,u,g,h,hd,he,ha⟩:=centerFrame hs.1 m
  have hs':=hs.push h hd
  rw [he] at hs'
  rw [h.sizes_eq m,he] at hc
  exact h.regular.mp (hs'.grip ha (fun hh=>hn (h.inverse.orbital.carry_neutral hh)) hc)

end Chambers.Hinge
