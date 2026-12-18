import CrowdLone261

/-! The lone source is active. Any competitor of the
opposite sign is the only possible other focal mark. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m s u : Plane} {M : Matrix2} {f g : Coeff} {w : Binest.Data} {t : ℝ}

structure Afloat (f : Coeff) (m : Plane) : Prop where
  active : Tests.At f m
  safe : Wheel.Safe f m
  clean : Tests.Clean (field f) m
  other : ∀ z v, z≠m → vel f z=0 → tr f z^2<4*det f z →
      vel f v=0 → 0<det f v → tr f m*tr f v<0 → z=v

theorem Afloat.pull (k : Pushes M u f g) (h : Afloat g (act M m+u)) : Afloat f m := by
  have ha := h.active.push k.inverse
  have hm : act (inv M) (act M m+u)+ -act (inv M) u=m := by simp [act_add,inv_act _ _ k.nonsingular]
  rw [hm] at ha
  refine ⟨ha,Wheel.Safe.pull k h.safe,Tests.Clean.unpush k h.clean,?_⟩
  intro z v he hz hd hv hu ht
  apply k.conjugacy.map.injective
  change act M z+u=act M v+u
  apply h.other (act M z+u) (act M v+u) (k.conjugacy.map.injective.ne he)
  · rw [k.forward,hz,act_zero]
  · rwa [(k.eigenvalues z).1,(k.eigenvalues z).2]
  · rw [k.forward,hv,act_zero]
  · rwa [(k.eigenvalues v).2]
  rwa [(k.eigenvalues m).1,(k.eigenvalues v).1]

theorem Afloat.rev (h : Afloat (-f) m) : Afloat f m := by
  refine ⟨by simpa using h.active.rev,h.safe.rev,?_,?_⟩
  · apply Tests.Clean.unscale (by norm_num : (-1:ℝ)≠0)
    rw [neg_one_smul];exact h.clean
  intro z v he hz hd hv hu ht
  apply h.other _ _ he
  · rw [Node.neg_vel,hz,neg_zero]
  · rwa [Node.neg_tr,Node.neg_det,neg_sq]
  · rw [Node.neg_vel,hv,neg_zero]
  · rwa [Node.neg_det]
  rwa [Node.neg_tr,Node.neg_tr,neg_mul_neg]

theorem Roots.afloat (h : Roots w) (ho : Oval (w.chart t)) (hb : tr (w.F t) w.b<0) :
    Afloat (w.F t) w.b := by
  have hu := hb
  rw [w.rateR h.B.ne'] at hu
  have hh : w.right<t := by linarith only [(div_lt_iff₀ h.B).mp hu]
  have ha := h.other ho hh.le
  have hc : condition (w.chart t) := ⟨ho,h.right.trans hh,h.full t⟩
  refine ⟨ha,low_safe hc (h.simple t) ha h.sides.2.1,?_,?_⟩
  · intro G hs P r hr hd
    have ht := ((signed_low hc ha.zero h.sides.2.1 hb.ne).2 G hr.1 hs).2 _ _ hr
    rw [hd,sub_self,mul_zero] at ht
    exact ht.false
  intro z v he hz hd hv hu ht
  have hn := (h.focus_eq ho hz hd).resolve_right he
  have ht' := pos_of_mul_neg_right ht hb.le
  rcases h.all hv with rfl|rfl|rfl|rfl
  · exact hn
  · exact ((h.signs t).2.2.1.not_gt hu).elim
  · exact (hb.not_gt ht').elim
  exact ((h.node ho).1.not_gt ht').elim

theorem low_afloat (ho : Oval p) (hs : SimpleZeros p.make) (hf : Full p.make)
    (hm : vel p.make m=0) (hy : m.2<0) (ht : tr p.make m<0)
    (hz : vel p.make s=0) (hd : det p.make s<0) (hu : 0<s.2) : Afloat p.make m := by
  obtain ⟨M,hM,k,he⟩ := unit_frame ho
  have ht' := (k.eigenvalues m).1.trans_lt ht
  have hh := unit_oval ho
  obtain ⟨w,h,ha,hv⟩ := below_form hh (Wheel.simple_push k hs) (hf.push k) rfl
    (m:=act M m+0) (by rw [k.forward,hm,act_zero]) (by rw [he];exact div_neg_of_neg_of_pos hy ho.offset)
    (s:=act M s+0) (by rw [k.forward,hz,act_zero]) ((k.eigenvalues s).2.trans_lt hd)
    (by rw [he];exact div_pos hu ho.offset)
  let t := (unit p).B
  change w.chart t=unit p at ha
  apply Afloat.pull k
  rw [←ha,hv] at ht' ⊢
  rw [←ha] at hh
  exact h.afloat hh ht'

theorem high_afloat (ho : Oval p) (hs : SimpleZeros p.make) (hf : Full p.make)
    (hm : vel p.make m=0) (hy : 0<m.2) (ht : 0<tr p.make m)
    (hz : vel p.make s=0) (hd : det p.make s<0) (hu : s.2<0) : Afloat p.make m := by
  have k := opp_frame p
  rw [neg_one_smul] at k
  apply Afloat.rev
  apply Afloat.pull k
  rw [show act (-Id2) m+0= -m by ext <;> simp [act,Id2]]
  exact low_afloat ho.opp (simple_opp hs) hf.opp (by rwa [opp_vel]) (neg_neg_of_pos hy)
    (by rw [opp_tr];exact neg_neg_of_pos ht) (s:= -s) (by rwa [opp_vel]) (by rwa [opp_det]) (neg_pos.mpr hu)
end Chambers.Fence.Crowd
