import MarinaOrder261
import EllipticForce261
import WheelMulti261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
open Wheel
variable {A:Matrix2}
theorem backwards (h:q*C<0) (k:Clear q B C t):Turns (direct q B C L (-t)) (poly q B C L):=by
  intro p
  rw [velocity]
  let v:=vel (poly q B C L) p
  by_cases hz:v=0
  · exact .inl ⟨by rw [show vel _ _=0 from hz,act_zero],hz⟩
  let w:=act (N q B C (-t)) v
  have hw:w≠0:=SaddleForm.nonzero_act ((dN h).trans_ne one_ne_zero) hz
  have hh:compose (N q B C t) (N q B C (-t))=Id2:=by rw [←N_add h,add_neg_cancel,startN]
  have ha:act (M q C t) (act (R q B C t) w)=v:=by
    rw [R,act_comp,←act_comp,redo h,act_id]
    dsimp only [w]
    rw [←act_comp,hh,act_id]
  have hb:act (M q C t) w=act (R q B C (-t)) v:=by rw [R,act_comp,neg_neg]
  have hd:=act_wedge (M q C t) w (act (R q B C t) w)
  rw [ha,hb,dM h,one_mul] at hd
  exact .inr (hd.symm ▸ k w hw)

theorem pull (h:Pushes A 0 f g) (hd:0<determinant A) (hg:Rotor g):Rotor f:=by
  have he:=h.forward 0
  have hh:=h.derivative 0
  simp only [act_zero,add_zero] at he hh
  refine ⟨?_,fun p hp=>?_⟩
  · by_contra hn;exact SaddleForm.nonzero_act h.nonsingular hn (he.symm.trans hg.base)
  have ht:=hg.rot _ (SaddleForm.nonzero_act h.nonsingular hp)
  simp only [initial,←act_comp (jac g 0),hh,act_comp,act_wedge] at ht
  exact pos_of_mul_pos_right ht hd.le

structure Ship (f:Coeff):Prop where
  reg:f∈U
  trace:0<tr f 0
  spin:Rotor f
  count:(sizes f 0).2=1
theorem Ship.pull (hg:Ship g) (h:Pushes A 0 f g) (hd:0<determinant A):Ship f:=by
  have he:tr g 0=tr f 0:=by simpa only [act_zero,add_zero] using (h.eigenvalues 0).1
  have ht:sizes f 0=sizes g 0:=by simpa only [act_zero,add_zero] using h.sizes_eq 0
  exact ⟨h.regular.mp hg.reg,he ▸ hg.trace,Marina.pull h hd hg.spin,ht.symm ▸ hg.count⟩
def Comes (g:Coeff):Prop:=∃ f,Ship f ∧ Turns f g
theorem Comes.advance (h:Comes g) (k:Corners.Room g 0) (ht:0<tr g 0):Rotor g:=by
  obtain ⟨f,h,he⟩:=h
  apply inward_rotor h.spin h.trace k.zero k.det ht
  refine Eventually.of_forall fun p=>?_
  rcases he p with hh|hh
  · rw [hh.1,hh.2];simp [wedge]
  exact hh.le
theorem Comes.noloop (h:Comes g) (k:Corners.Room g 0) (hg:Rotor g):¬circuit g:=by
  intro he
  obtain ⟨N⟩:=network_of_circuit he
  obtain ⟨p,K,hp,ha,hK,hsep⟩:=anchored_network (N.interior k.inf (by rw [k.low];norm_num)) k.simple k.inf k.zero k.det
  have he:=k.unique hp (focus_index ha).le
  subst p
  obtain ⟨f,h,he⟩:=h
  exact he.no_network h.spin h.reg h.trace h.count (hK.guard hg k.det) hsep
theorem Comes.forced (h:Comes g) (k:Corners.Room g 0) (ht:0<tr g 0):Tests.Forced g 0:=by
  have hg:=h.advance k ht
  obtain ⟨f,h,he⟩:=h
  have hp:=occupied_iff.mpr (h.count.trans_ne one_ne_zero)
  have hd:0<det f 0:=by nlinarith only [(occupied_focus hp).2,sq_nonneg (tr f 0)]
  obtain ⟨K,hK,_,hh⟩:=hp
  exact he.forced (periodic_guard h.spin hd hK.1 hh) (RegularRim.of_orbit hK.1)
    hg ht k.det k.simple ((infinity_regular_iff _).mp k.inf).1
theorem Comes.robust (h:Comes g) (k:Corners.Room g 0) (ht:0<tr g 0):Tests.Robust g 0:=
  (h.forced k ht).robust (k.nobad ht.ne') k.inf (h.noloop k (h.advance k ht)) (fun _ x=>k.surround x)

end Chambers.Rock.Marina
