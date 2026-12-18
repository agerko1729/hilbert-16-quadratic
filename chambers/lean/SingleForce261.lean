import SingleMove261
import SingleVacant261
import SingleSided261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed.Gear
open Chambers.Affine Wheel
variable {z : Gear} {t : ℝ}
def shift (t:ℝ) : Matrix2 := ((1,0),(-t,1))
theorem direct (t:ℝ) : determinant (shift t)≠0 := by simp [shift,determinant,wedge]
def turn (z : Gear) (t : ℝ) := change (shift t) 0 z.opposite
theorem steer (z : Gear) (t : ℝ) : Pushes (shift t) 0 z.opposite (z.turn t) := change_spec _ _ _ (direct t)

theorem Live.compare (h : z.Live) (hs : (z.roll t).Live) (p : Plane) :
    vel (z.roll t).opposite p=vel (z.turn t) p+(z.v*t*(z.roll t).slope p) • p+(0,2*z.v*t*p.2) := by
  have hk := (z.steer t).forward (p.1+t*p.2,p.2)
  have hu : act (shift t) (p.1+t*p.2,p.2)+0=p := by ext <;>simp [act,shift]
  rw [hu] at hk
  rw [hk,(z.roll t).field hs.a.ne',z.field h.a.ne']
  ext <;>simp [act,shift,Gear.roll,d,slope] <;>ring

theorem Live.push (h : z.Live) (hn : z.Quiet) (ht : 0<t) (hs : (z.roll t).Live) :
    (z.roll t).data.Pure := by
  let b := z.steer t
  have hz := (frame_zeros b 0).mpr z.base
  have hd := b.eigenvalues 0
  rw [act_zero,add_zero] at hz hd
  have hm : ¬Tests.At (z.turn t) 0 := by
    intro he
    have hu := he.push b.inverse
    rw [act_zero,neg_zero,add_zero] at hu
    exact hn hu
  apply hs.clear
  apply hs.vacant (z.turn t) hz (hd.2.symm ▸ h.index) (hd.1.symm ▸ h.time) (Flank.finite_push b h.finite) hm
  intro K hK hk p hp
  exact ⟨2*z.v*t,z.v*t*(z.roll t).slope p,mul_pos (mul_pos (by norm_num) h.speed) ht,
    mul_nonneg (mul_pos h.speed ht).le (hs.sight hK hk hp),h.compare hs p⟩

theorem Live.pull (h : z.Live) (hn : z.Quiet) (ht : 0<t) (hs : (z.drift t).Live) :
    (z.drift t).data.Pure := by
  apply hs.clear
  apply hs.vacant z.opposite z.base h.index h.time h.finite hn
  intro K hK hk p hp
  have hv := hs.sided hK hk hp
  refine ⟨2*z.v*t*(z.drift t).slope p,0,mul_pos (mul_pos (mul_pos (by norm_num) h.speed) ht) hv,le_rfl,?_⟩
  rw [zero_smul,add_zero,(z.drift t).field hs.a.ne',z.field h.a.ne']
  ext <;>simp [Gear.drift,d,slope] <;>ring
end Chambers.Twin.Branch.Mixed.Gear