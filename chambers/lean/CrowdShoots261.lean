import CrowdRise261

/-! A strong source stays active as far as the first invariant
axis through the saddle. Before that event all competitors
stay unoccupied and strong. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F reachTime)
variable {f : Coeff} {a b t : ℝ} {s z : Plane}

def depth (a : ℝ) (f : Coeff) (s : Plane) := (imageAt a f s).2
theorem rotor_high {M : Matrix2} {p : Offset.Raw} {u : Plane} (k : Pushes M u f p.make)
    (hd : 0<determinant M) (hr : Wheel.Rotor f) : 0<(act M 0+u).2 := by
  let w : Plane := (1,0)
  let v := act (inv M) w
  have he : act M v=w := act_inv M w hd.ne'
  have hn : v≠0 := by intro h;rw [h,act_zero] at he;have := congrArg Prod.fst he;norm_num [w] at this
  have hv := hr.rot v hn
  have hh : 0<wedge w (act (jac p.make (act M 0+u)) w) := by
    rw [←he,←act_comp (jac p.make _) M v,k.derivative,act_comp,act_wedge]
    exact mul_pos hd hv
  simpa [w,wedge,act,jac,Offset.Raw.make] using hh

structure Shoots (f : Coeff) (a b : ℝ) (s : Plane) : Prop extends TurnBase f a b where
  simple : SimpleZeros f
  full : Full f
  station : vel f s=0
  saddle : det f s<0
  unique : ∀z,vel f z=0 → det f z<0 → z=s
  rotor : Wheel.Rotor f
  dark : Dark f 0
  active : Tests.At f 0

theorem Venture.shoots (h : Venture a b f s) (ht : t∈Icc 0 (reachTime a b f)) : Shoots (F a b f t) a b s :=
  ⟨h.base t,h.simple t,h.filled t,(h.fixed t s).mpr h.station,by
    rw [h.det_now];exact mul_neg_of_pos_of_neg (Node.Elliptic.detM_pos h.pos _) h.saddle,
    h.solo _,h.rotates ht,h.stable_dark ht,h.active ht⟩

namespace Shoots
variable (h : Shoots f a b s)
include h
theorem high : 0<depth a f 0 := rotor_high h.toTurnBase.push h.toTurnBase.direct h.rotor
theorem moves : vel (seen a f).make (imageAt a f s)=0 := by
  rw [imageAt,h.toTurnBase.push.forward,h.station,act_zero]
theorem index : det (seen a f).make (imageAt a f s)<0 :=
  (h.toTurnBase.push.eigenvalues s).2.trans_lt h.saddle
theorem value : tr (seen a f).make (imageAt a f 0)=tr f 0 := (h.toTurnBase.push.eigenvalues 0).1
theorem here : Tests.At (seen a f).make (imageAt a f 0) := h.active.push h.toTurnBase.push
theorem sense (ht : 0<tr f 0) (hg : (seen a f).g<0) : 0≤(seen a f).B :=
  reversed_tilt h.toTurnBase.model hg (h.full.push h.toTurnBase.push) h.here h.high (ht.trans_eq h.value.symm)
theorem free (hv : 0<depth a f s) (hb : (seen a f).g<0 → 0≤(seen a f).B) : Clear f 0 := by
  have k := h.toTurnBase.push
  apply Clear.pull k
  by_cases hg : (seen a f).g=0
  · exact h.toTurnBase.model.line_clear hg h.here h.high h.moves h.index hv
  exact mark_clear h.toTurnBase.model hg (Wheel.simple_push k h.simple) h.here h.high h.moves h.index hv
    (h.dark.push k) hb
theorem usable (hb : (seen a f).B≠0) : Check f 0 := by
  have k := h.toTurnBase.push
  apply Check.pull k
  by_cases hg : (seen a f).g=0
  · exact h.toTurnBase.model.line_check hg hb h.here.zero
  exact mark_check h.toTurnBase.model hg hb (h.full.push k) h.here h.high
theorem align_of {p : Offset.Raw} {M : Matrix2} {u : Plane}
    (k : Pushes M u f p.make) (hk : 0<determinant M) (ho : Model p) (hy : (act M s+u).2=0) (ht : tr f 0≠0) : f∈U := by
  have hz : vel p.make (act M s+u)=0 := by rw [k.forward,h.station,act_zero]
  have he := (rectangular _).xy hz
  change (act M s+u).1*(act M s+u).2= -p.g at he
  rw [hy,mul_zero] at he
  have hg := neg_eq_zero.mp he.symm
  apply k.regular.mp
  apply ho.line_usable (mt k.inverse.infinity h.inf)
    ((Node.Elliptic.direct_tags k h.inf hk).2.symm.trans h.dir)
    (Wheel.simple_push k h.simple) (h.full.push k) hg hy ((k.eigenvalues s).2.trans_lt h.saddle) _ (h.active.push k) (rotor_high k hk h.rotor) ((k.eigenvalues 0).1.trans_ne ht)
  intro z hz hd
  obtain ⟨q,rfl⟩ := Wheel.surj_frame k z
  rw [(k.eigenvalues q).2] at hd
  rw [h.unique q ((Wheel.frame_zeros k q).mp hz) hd]
theorem align (hy : depth a f s=0) (ht : tr f 0≠0) : f∈U :=
  h.align_of h.toTurnBase.push h.toTurnBase.direct h.toTurnBase.model hy ht
end Shoots
end Chambers.Fence.Crowd
