import SingleOpen261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch.Mixed.Gear
open Chambers.Affine Wheel
variable (z : Gear) (t : ℝ)
def drift := { z with m:=z.m-t }
def roll : Gear := ⟨z.v,z.B+z.r*t,z.a-2*z.m*t+t^2,z.m-t,z.r-t,z.u-2*z.m*t+t^2⟩
theorem start : z.roll 0=z ∧ z.drift 0=z := by simp [roll,drift]
theorem shade_roll : (z.roll t).shade=z.shade := by unfold shade gap roll;dsimp;ring
theorem shade_drift : (z.drift t).shade=z.shade+2*z.r*t := by unfold shade gap drift;dsimp;ring
theorem turn_roll : (z.roll t).d=z.d-3*t := by unfold d roll;dsimp;ring
theorem turn_drift : (z.drift t).d=z.d-2*t := by unfold d drift;dsimp;ring
variable {z t}

theorem Live.roll (h : z.Live) (ht : 0≤t) (ha : 0<z.B+z.r*t)
    (hs : 2*z.m*z.r<z.a-z.B+t*(z.r-t)) (hr : 0<(z.r-t)*z.shade) :
    (z.roll t).Live := by
  refine ⟨h.speed,ha,?_,?_,?_,?_,?_,?_⟩
  · have he := mul_nonpos_of_nonpos_of_nonneg h.other.le ht
    unfold d at he
    dsimp [Gear.roll];linarith only [h.width,he,sq_nonneg t]
  · dsimp [Gear.roll];linarith only [h.scale]
  · dsimp [Gear.roll];linarith only [h.roots]
  · rw [turn_roll];linarith only [h.other,ht]
  · dsimp [Gear.roll];linarith only [hs]
  rw [shade_roll];exact hr
theorem Live.move (h : z.Live) (ht : 0≤t) (hr : t<z.r) : (z.roll t).Live :=
  h.roll ht (add_pos_of_pos_of_nonneg h.amp (mul_nonneg (ht.trans hr.le) ht))
    (h.split.trans_le (le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr hr.le))))
    (mul_pos (sub_pos.mpr hr) (pos_of_mul_pos_right h.dark (ht.trans hr.le)))
theorem Live.drift (h : z.Live) (ht : 0≤t) (hm : (z.m-t)^2<z.u)
    (hs : 2*(z.m-t)*z.r<z.a-z.B) : (z.drift t).Live := by
  refine ⟨h.speed,h.amp,h.width,h.scale,hm,?_,hs,?_⟩
  · rw [turn_drift];linarith only [ht,h.other]
  rw [shade_drift]
  change 0<z.r*(z.shade+2*z.r*t)
  linarith only [h.dark,mul_nonneg (sq_nonneg z.r) ht]

theorem across {Z : ℝ → Gear} (ht : 0<t)
    (hc : ∀s∈Icc 0 t,ContinuousAt (fun s => (Z s).v) s ∧ ContinuousAt (fun s => (Z s).B) s ∧
      ContinuousAt (fun s => (Z s).a) s ∧ ContinuousAt (fun s => (Z s).m) s ∧
      ContinuousAt (fun s => (Z s).r) s ∧ ContinuousAt (fun s => (Z s).u) s)
    (ha : ∀s∈Icc 0 t,(Z s).Live ∧ (Z s).data.Pure) :
    JoinedIn Pair.mixed (Z 0).face (Z t).face := by
  have hv (s) (hs : s∈Icc 0 t) : ContinuousAt (fun s => (Z s).face) s := by
    obtain ⟨hv,hb,ha',hm,hr,hu⟩ := hc _ hs
    have hp := (ha _ hs).1.a.ne'
    apply ContinuousAt.prodMk _ continuousAt_const
    apply continuousAt_pi.mpr
    intro i;fin_cases i <;> simp [data,Pair.form,d] <;> fun_prop (disch := exact hp)
  let p := fun s => (Z (s*t)).face
  have hq (s) (hs : s∈unitInterval) : s*t∈Icc 0 t :=
    ⟨mul_nonneg hs.1 ht.le,mul_le_of_le_one_left ht.le hs.2⟩
  have hh : ContinuousOn p unitInterval := fun s hs =>
    ((hv _ (hq s hs)).comp_of_eq (continuousAt_id.mul continuousAt_const) rfl).continuousWithinAt
  apply JoinedIn.ofLine hh (by simp [p]) (by simp [p])
  rintro _ ⟨s,hs,rfl⟩;exact (ha _ (hq _ hs)).2.inside
end Chambers.Twin.Branch.Mixed.Gear