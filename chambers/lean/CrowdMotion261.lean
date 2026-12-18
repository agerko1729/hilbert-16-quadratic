import CrowdFold261
import EllipticChart261

/-! A rectangular chart along all turns of a definite factor.
It remains continuous at the axis and at zero shear. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
open Node (Factored)
variable {f : Coeff} {a b : ℝ}

structure TurnBase (f : Coeff) (a b : ℝ) : Prop where
  inf : ¬badInfinity f
  degree : leadingTag f=2
  dir : angularTag f=1
  pos : b^2<4*a
  factor : Factored f a b

def rotorMap (a : ℝ) (f : Coeff) := Node.Elliptic.align (Node.Elliptic.edge a f)
def rotated (a : ℝ) (f : Coeff) := change (rotorMap a f) 0 f
def frame (a : ℝ) (f : Coeff) := compose (Chart.shear (rotated a f)) (rotorMap a f)
def startAt (a : ℝ) (f : Coeff) := Chart.offset (rotated a f)
def imageAt (a : ℝ) (f : Coeff) (p : Plane) := act (frame a f) p+startAt a f
def temp (a : ℝ) (f : Coeff) := Chart.process (rotated a f)
def seen (a : ℝ) (f : Coeff) : Raw := unpack (temp a f)

namespace TurnBase
variable (h : TurnBase f a b)
include h
theorem nonzero : Node.Elliptic.edge a f≠0 := by
  intro he
  have ha : a≠0 := (show 0<a by linarith only [h.pos,sq_nonneg b]).ne'
  have hz := congrArg Prod.fst he
  have hw := congrArg Prod.snd he
  simp [Node.Elliptic.edge,ha] at hz hw
  have hd := (infinity_regular_iff f).mp h.inf
  apply hd.2
  obtain ⟨u,v,hg⟩ := h.factor
  have h₁ := hg (1,0)
  have h₂ := hg (0,1)
  simp [ang,hom,Node.Q,hz,hw,ha] at h₁ h₂
  have hu : u=0 := by simpa [ha] using h₁
  have hv : v=0 := by simpa using h₂.symm
  have h₃ := hg (1,1)
  have h₄ := hg (-1,1)
  simp [ang,hom,hz,hw,hu,hv] at h₃ h₄
  have he : f 10=f 3 := by linarith only [h₃,h₄]
  simp [delta,Binary.delta,hz,hw,he]
theorem rot : 0<determinant (rotorMap a f) := by rw [rotorMap,Node.Elliptic.align_det];exact sq_pos h.nonzero
theorem pre : Pushes (rotorMap a f) 0 f (rotated a f) := change_spec _ _ _ h.rot.ne'
theorem axis : rotated a f 9=0 := by
  have he := h.pre.angular (Node.Elliptic.edge a f)
  rw [rotorMap,Node.Elliptic.align_edge,Node.Elliptic.edge_root h.factor h.pos,mul_zero] at he
  simpa [ang,hom,(sq_pos h.nonzero).ne'] using he
theorem entry : rotated a f 10≠0 := by
  have ht := ((Node.Elliptic.direct_tags h.pre h.inf h.rot).1.symm.trans h.degree)
  have hh := Binary.definite_iff.mp ht 1 0 (.inl one_ne_zero)
  intro hz;simp [Binary.halfJac,h.axis,hz] at hh
theorem tilt : 0<determinant (Chart.shear (rotated a f)) := Chart.shear_direct h.entry
theorem direct : 0<determinant (frame a f) := by rw [frame,det_comp];exact mul_pos h.tilt h.rot
theorem send : Pushes (Chart.shear (rotated a f)) (startAt a f) (rotated a f) (temp a f) := change_spec _ _ _ h.tilt.ne'
theorem spec : (seen a f).make=temp a f := unpack_spec (Chart.processed h.entry h.axis)
theorem push : Pushes (frame a f) (startAt a f) f (seen a f).make := by
  rw [h.spec];simpa only [frame,act_zero,zero_add] using h.pre.comp h.send

theorem continuous_step : ContinuousAt (rotated a) f := by
  have he : Continuous (rotorMap a) := by unfold rotorMap Node.Elliptic.align Node.Elliptic.edge;fun_prop
  exact change_contAt he.continuousAt continuousAt_const continuousAt_id h.rot.ne'
theorem continuous_offset : ContinuousAt (startAt a) f := by
  have hc := h.continuous_step
  have hA (i : Fin 12) : ContinuousAt (fun v=>rotated a v i) f := (continuous_apply i).continuousAt.comp hc
  have he := h.entry
  unfold startAt Chart.offset;fun_prop
theorem continuous_temp : ContinuousAt (temp a) f := by
  have hc := h.continuous_step
  have hA (i : Fin 12) : ContinuousAt (fun v=>rotated a v i) f := (continuous_apply i).continuousAt.comp hc
  have he : ContinuousAt (fun g=>Chart.shear (rotated a g)) f := by unfold Chart.shear;fun_prop
  exact change_contAt he h.continuous_offset hc h.tilt.ne'
theorem continuous_position (p : Plane) : ContinuousAt (fun g=>imageAt a g p) f := by
  have hc := h.continuous_step
  have hA (i : Fin 12) : ContinuousAt (fun v=>rotated a v i) f := (continuous_apply i).continuousAt.comp hc
  have hp := h.continuous_offset
  have hm : Continuous (rotorMap a) := by unfold rotorMap Node.Elliptic.align Node.Elliptic.edge;fun_prop
  have he : ContinuousAt (fun g=>Chart.shear (rotated a g)) f := by unfold Chart.shear;fun_prop
  have hm' : Continuous (fun q : Matrix2 × Matrix2=> compose q.1 q.2) := by unfold compose act;fun_prop
  have hd : ContinuousAt (frame a) f := hm'.continuousAt.comp (he.prodMk hm.continuousAt)
  have hc' : Continuous (fun M : Matrix2=> act M p) := by unfold act;fun_prop
  exact (hc'.continuousAt.comp hd).add hp
end TurnBase
end Chambers.Fence.Crowd
