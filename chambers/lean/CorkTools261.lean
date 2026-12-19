import CorkScale261
import RimMissing261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
open Twin.Pair (Absent)
theorem scale_none (hs:0<s) (hh:Absent (s • f) p):Absent f p:=by
  constructor
  · intro hv K hk he
    have hg:Node.Focus (jac (s • f) p):=by
      rw [Node.Focus,trace_jac,determinant_jac] at hv ⊢
      rw [smul_tr,smul_det];linarith only [mul_pos (sq_pos_of_pos hs) (sub_pos.mpr hv)]
    have hv:=he.transport (clockChange f s hs.ne')
    change Separate (s • f) (id '' K) at hv
    exact hh.safe hg _ (hk.scale hs.ne') (by rwa [image_id] at hv)
  intro hp
  apply hh.none
  refine ⟨?_,?_,?_⟩
  · rw [Chambers.vel,smul_hom,←vel,hp.zero,smul_zero]
  · rw [smul_det];exact mul_pos (sq_pos_of_pos hs) hp.det
  let k:=clockChange f s hs.ne'
  have he:(field (s • f)).trace (k.map p)=k.scale*(field f).trace p:=by
    rw [field_trace,field_trace];exact smul_tr _ _ _
  exact hp.showUp.map k he
namespace Tool.Law
variable {w:Tool} {a:Sheet} {r d e:ℝ} (h:w.Law a r d e)
include h
theorem spot:act w.mat (loc (w.view a r))=loc a:=by
  let p:=act (inv w.mat) (loc a)
  have ha:act w.mat p=loc a:=act_inv _ _ h.orient.ne'
  have hp:p≠0:=by
    intro he;rw [he,act_zero] at ha
    have hv:0=1-a.u:=congrArg Prod.fst ha;linarith only [hv,h.valid.un]
  have hu:sc (w.view a r) p=0:=by
    have he:=h.sec p;rw [ha,chord h.valid] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_pos h.u h.b).ne'
  have hk:Chambers.vel (seek (w.view a r) (w.shell r) 0 0) p=0:=by
    have hi:Chambers.vel (w.speed • seek (w.view a r) (w.shell r) 0 0) p=0:=(frame_zeros h.sends p).mp (by rw [add_zero,ha];exact zero r d e h.valid)
    rw [Chambers.vel,smul_hom,smul_eq_zero] at hi
    exact hi.resolve_left h.fast.ne'
  have he:=terms (w.view a r) (w.shell r) 0 0 p
  rw [hk,Prod.snd_zero,hu,zero_mul,add_zero] at he
  rw [←h.config.1.same p hp hu he.symm];exact ha
theorem inside:(w.view a r).Side:=by
  apply h.config.1.side
  have he:=h.ledge (loc (w.view a r))
  rw [h.spot] at he
  exact pos_of_mul_pos_right ((limit h.valid).trans_eq he) (mul_pos h.v h.b).le
theorem fixed (ht:tr (seek a r d e) 0=w.speed*t):Pushes w.mat 0 (w.speed • (w.view a r).F t) (seek a r d e):=by
  have hz:tr (seek (w.view a r) (w.shell r) 0 0) 0=t:=by
    have hu:=(h.sends.eigenvalues 0).1
    rw [act_zero,zero_add,ht,smul_tr] at hu
    exact (mul_left_cancel₀ h.fast.ne' hu).symm
  rw [(center _ _ _ _).2.2] at hz
  have he:w.shell r=r₀ (w.view a r) t:=by unfold r₀ at *;linarith only [hz]
  rw [←start,←he];exact h.sends
theorem occupancy (ht:tr (seek a r d e) 0=w.speed*t)
    (hh:Absent (seek a r d e) (loc a)):Absent ((w.view a r).F t) (loc (w.view a r)):=
  scale_none h.fast (absent_pull (h.fixed ht) (by rw [add_zero,h.spot];exact hh))
theorem finite:(zeros (seek a r d e)).Finite:=by
  let t:=tr (seek a r d e) 0/w.speed
  have ht:tr (seek a r d e) 0=w.speed*t:=(mul_div_cancel₀ _ h.fast.ne').symm
  apply lifted (h.fixed ht).inverse
  apply (Zeros.finite (h.inside.good.hl t) (h.inside.good.simple t)).subset
  intro p hp
  change Chambers.vel (_ • _) p=0 at hp
  rw [Chambers.vel,smul_hom,smul_eq_zero] at hp
  exact hp.resolve_left h.fast.ne'
end Tool.Law
end Sheet.Bowing
end Chambers.Sct.Inlet
