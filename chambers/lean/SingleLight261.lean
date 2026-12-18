import SingleBroad261
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Twin.Pair
variable {v : Well}
theorem Inlet.rim (h : v.Inlet) (ht : 0<v.traceSeed v.a) {p : Plane} (hz : vel (v.ear v.seed) p=0)
    (hn : p≠(1,0)) : tr (v.ear v.seed) p<0 ∨ act (v.axes v.seed) p+v.middle=v.pole (-v.c) := by
  have hw := h.toWide
  have hc := hw.sec_pair h.gap
  let q := act (v.axes v.seed) p+v.middle
  have hu : vel (-v.F v.seed) q=0 := (Wheel.frame_zeros hc _).mpr hz
  rw [Node.neg_vel,neg_eq_zero] at hu
  have he : q≠v.M := by rw [←hw.ear_base (t:=v.seed)];exact hc.conjugacy.map.injective.ne hn
  have hm : tr (v.ear v.seed) p= -tr (v.F v.seed) q := by rw [←(hc.eigenvalues p).1,Node.neg_tr]
  rw [hm]
  rcases hw.list hu with e|e|e|e
  · exact (he e).elim
  · left;rw [e];exact neg_neg_of_pos ht
  · left;rw [e];exact neg_neg_of_pos h.traceN
  exact .inr e


theorem Inlet.sided (h : v.Inlet) (ht : 0<v.traceSeed v.a) : AlignMark.descends (v.link.form (-v.link.β)) (1,0) := by
  rw [pin_link]
  intro p hp hn
  rcases h.rim ht hp hn with he|he
  · exact .inl he
  exact .inr (h.toWide.backwards h.gap (by rw [he];exact inv_lt_zero.mpr (neg_neg_of_pos (h.left.trans h.lower))))
end Chambers.Flank.Well
namespace Chambers.AlignMark
open Chambers.Affine
theorem descends.retime {f : Coeff} {p : Plane} {c : ℝ} (h : descends (c • f) p) (hc : 0<c) : descends f p := by
  intro q hq hn
  rcases h q ((TraceWall.origin_scale hc.ne').mpr hq) hn with ht|ht
  · left;rw [smul_tr] at ht;exact neg_of_mul_neg_right ht hc.le
  right;intro v hv he
  have ha : ang (-(c • f)) v=c*ang (-f) v := by simp [ang,hom];ring
  have hu : turn (-(c • f)) q v=c*turn (-f) q v := by simp [turn,jac,act,wedge];ring
  exact pos_of_mul_pos_right (hu ▸ ht v hv (by rw [ha,he,mul_zero])) hc.le
end Chambers.AlignMark
namespace Chambers.Twin.Branch.Mixed.Port.Cabin
open Chambers.Affine
variable {a : Pair} {w : Flank.Well} {c : ℝ} {N : Matrix2} {s : Plane}
theorem dark (h : Cabin (a.form (-a.β)) w c N s) (ha : a.Good) (hb : 0<a.β) (hw : w.A<0) :
    w.Inlet ∧ 0<w.traceSeed w.a ∧ a.quantity<0 ∧ AlignMark.descends (a.form (-a.β)) (1,0) := by
  obtain ⟨d,hd,he⟩ := h.diagonals ha
  have ht : 0<w.link.β := by rw [he];exact mul_pos h.pos hb
  have hn : 0<w.barrier := pos_of_mul_pos_right ht h.wide.step.le
  have hs := (sub_pos.mp hn).trans (mul_neg_of_neg_of_pos hw h.wide.left)
  have hr := h.wide.dark_score h.clear hw hs
  have hh : w.Inlet := ⟨h.wide,h.clear,hn,hr⟩
  have hp := zero_lt_one.trans h.wide.right
  have hu : 0<w.traceSeed w.a := by
    rw [h.wide.flow hp.ne']
    exact mul_pos (div_pos (sub_pos.mpr h.wide.right) hp) (sub_pos.mpr
      ((mul_neg_of_neg_of_pos hw hp).trans (neg_pos.mpr hs)))
  have hf : w.link.criterion<0 := (Pair.negative_iff (h.wide.twin_good _)).mpr (h.wide.focal.mpr hr)
  rw [he,Pair.stretch_criterion a c d hd.ne'] at hf
  refine ⟨hh,hu,(Pair.negative_iff ha).mp (neg_of_mul_neg_right hf (div_pos (sq_pos_of_pos h.pos) hd).le),?_⟩
  have hj := hh.sided hu
  have hk : Pushes (Pair.diag d) 0 (c • a.form (-a.β)) (w.link.form (-w.link.β)) := by
    rw [he,show -(a.stretch c d).β=c*(-a.β) by simp [Pair.stretch]]
    exact Pair.stretch_frame hd.ne' _ _ _
  have hv : 0<determinant (inv (Pair.diag d)) := by
    have hx := inv_comp _ hk.nonsingular
    have hg := congrArg determinant hx
    rw [det_comp] at hg
    have hs : 0<determinant Id2 := by norm_num [Id2,determinant,wedge]
    exact pos_of_mul_pos_left (hg.symm ▸ hs) (by simpa [Pair.diag,determinant,wedge] using hd.le)
  have hn := hj.push hk.inverse hv
  have ht : act (Pair.diag d) (1,0)=(1,0) := by simp [act,Pair.diag]
  rw [←ht,inv_act _ _ hk.nonsingular,act_zero,neg_zero,add_zero] at hn
  exact hn.retime h.pos
end Chambers.Twin.Branch.Mixed.Port.Cabin