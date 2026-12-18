import AscendBasinShear261

/-! Along the full velocity tilt the preserved affine
zeros and guard ordering exclude finite saddle networks
in the indefinite sector. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Shear
open Chambers.Affine
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {s : ℝ} {m : Plane}

theorem image_zero (h : 1<p.A) (hs : 0<s) (he : p.field.eval m=0) :
    (push p s).field.eval (send p s m)=0 := by
  rw [evalu]
  change send p s m∈zeros (model (push p s))
  rw [send,Wheel.frame_zeros (pushes h hs),affine_zeros hs]
  exact (evalu p m).symm.trans he

theorem image_data (h : 1<p.A) (hs : 0<s) (z : Plane) :
    (push p s).field.det (send p s z)=s^2*p.field.det z ∧
      (push p s).field.trace (send p s z)=s*(p.field.trace z+ε p s*z.2) := by
  have hv := (pushes h hs).eigenvalues z
  rw [(eigen (p:=p) (s:=s) z).1,(eigen (p:=p) (s:=s) z).2] at hv
  simpa only [←field_det,←field_trace,model_field,send] using And.intro hv.2 hv.1

theorem simple (h : 1<p.A) (hs : 0<s) (he : SimpleZeros (model p)) :
    SimpleZeros (model (push p s)) := by
  apply Wheel.simple_push (pushes h hs)
  intro z hz
  change z∈zeros (amend p s) at hz
  rw [affine_zeros hs] at hz
  rw [(eigen z).1]
  exact mul_ne_zero (pow_ne_zero _ hs.ne') (he z hz)

theorem guard (t : Stack p m) (h : 1<p.A) (hs : 0<s) (ht : s≤1) (hu : model p∈U)
    (htr : p.field.trace m<0) (hp : send p s m∈(push p s).field.good) :
    Wheel.Safe (model (push p s)) (send p s m) := by
  have he := pushes h hs
  have ho : act (inv (mat p s)) (send p s m)+ -act (inv (mat p s)) 0=m := by
    rw [send,add_zero,inv_act _ _ he.nonsingular,act_zero,neg_zero,add_zero]
  apply Wheel.Safe.pull he.inverse
  rw [ho]
  have hf : Node.Focus (jac (amend p s) m) := by
    rw [Node.Focus,trace_jac,determinant_jac,←(he.eigenvalues m).1,←(he.eigenvalues m).2,
      ←field_trace,←field_det,model_field]
    exact hp.2
  have hv : 0<(jac (amend p s) m).1.2 := by
    simpa [jac,amend] using mul_pos hs t.low.pos
  exact safe_forward t hu htr (affine_zeros hs) hf hv (toward h hs ht)

theorem clear (t : Stack p m) (h : 1<p.A) (hs : 0<s) (ht : s≤1) (hu : model p∈U)
    (htr : p.field.trace m<0) (hc : 0≤p.C) (ha : Area (push p s)) : Clear (push p s) := by
  have hb : SimpleZeros (model p) :=
    fun z hz he => (regular_iff _).mp hu (.inl ⟨z,hz,.inl he⟩)
  have hb' := simple h hs hb
  refine ⟨hb',fun hn => ?_⟩
  have hpos : 0<(send p s m).2 := by rw [coords];exact mul_pos (N_pos h hs) t.low.pos
  have hd : 0<(push p s).field.det (send p s m) := by
    rw [(image_data h hs m).1]
    exact mul_pos (sq_pos_of_pos hs) (FourCycles.good_det t.good)
  obtain ⟨hg,K,hk,hj⟩ := ha.anchor (mul_nonneg (sq_nonneg _) hc) hb'
    (image_zero h hs t.low.zero) hd hpos hn
  exact guard t h hs ht hu htr hg K hk hj

end Chambers.Ascend.Basin.Shear