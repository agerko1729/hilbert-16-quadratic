import DuplexParity261
import DuplexSteady261

/-! Regularity of the one-direction two-orbit sink
with a compulsory orbit on the opposite side. -/
open Set
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Two (model asRaw Bay σ Below spec)
variable {p : Params} {m n : Plane} {x y : ℝ}

structure Strong (p : Params) (m : Plane) : Prop extends Bay p where
  down : Below p
  zero : p.field.eval m=0
  high : 0<m.2
  det : 0<p.field.det m
  trace : p.field.trace m<0
  only : ∀v,p.field.eval v=0 → 0<v.2 → v=m
theorem Strong.ends (h : Strong p m) : ∃n,Ends (asRaw p) m n ∧ tr (model p) n<0 :=
  h.toBay.ends h.down h.zero h.high h.det h.only
theorem Strong.cold (h : Strong p m) : tr (model p) m<0 := (Ascend.trace _ _).symm.trans_lt h.trace

structure Pair (p : Params) (m : Plane) where
  lo : ℝ
  hi : ℝ
  left : Cross p m lo
  right : Cross p m hi
  lt : lo<hi

theorem Pair.count (s : Pair p m) (ht : p.field.trace m≠0) : 2≤(p.field.nest m).encard := by
  have hh : {s.lo,s.hi}⊆Ascend.hits p.field m := pair_subset ⟨s.left.ray,sub_eq_zero.mpr s.left.fix⟩
    ⟨s.right.ray,sub_eq_zero.mpr s.right.fix⟩
  rw [←encard_pair s.lt.ne]
  exact (encard_mono hh).trans (Ascend.hit_count (FourCycles.enclosed_good s.left.surrounds s.left.zero)
    (FourCycles.Confinement.horiz p) ht)
theorem pair (hm : p.field.eval m=0) (hy : 0<m.2) (hn : 2≤(p.field.nest m).encard) : Nonempty (Pair p m) := by
  have hh : ¬(Ascend.hits p.field m).Subsingleton := by
    intro he
    have hp := (hn.trans (Ascend.nest_hits p m)).trans (encard_le_one_iff_subsingleton.mpr he)
    norm_num at hp
  obtain ⟨a,ha,b,hb,he⟩ := not_subsingleton_iff.mp hh
  have hc (t : ℝ) (ht : t∈Ascend.hits p.field m) : Cross p m t := ⟨hm,hy,ht.1,sub_eq_zero.mp ht.2⟩
  rcases lt_or_gt_of_ne he with hi|hi
  · exact ⟨⟨a,b,hc _ ha,hc _ hb,hi⟩⟩
  exact ⟨⟨b,a,hc _ hb,hc _ ha,hi⟩⟩

theorem Pair.domain (v : Pair p m) (h : Bay p) (ht : p.field.trace m<0) :
    ∃b,FourCycles.Positive.Represents p b ∧ b.d<0 ∧ b.cutoff^2<b.S := by
  open FourCycles Saddle in
  have hv := v.count ht.ne
  have hu : ¬(p.field.nest m).Subsingleton := by
    intro he
    have hp := hv.trans (encard_le_one_iff_subsingleton.mpr he)
    norm_num at hp
  have hm : m∈p.field.marks := encard_pos.mp ((by norm_num : (0:ℕ∞)<2).trans_le hv)
  obtain ⟨b,hb,hl,_⟩ := One.opposite_domain h.range h.gap (regular_nest h.range v.left.pos) hu
  rcases Params.sign_of_upper_mark h.range v.left.pos hm with ⟨_,ha⟩|⟨ha,_⟩|⟨ha,_⟩
  · have hs := mul_pos (add_pos zero_lt_one h.A) ha
    rw [hb.shift_eq] at hs
    exact ⟨b,hb,neg_of_mul_pos_right (pos_of_mul_pos_left hs (add_pos h.A b.S_pos).le)
      (neg_nonpos.mpr b.u_pos.le),hl⟩
  · exact (ht.ne ha).elim
  exact (ht.not_gt ha).elim

theorem Pair.simple (h : Strong p m) (v : Pair p m) (hr : Cross p m x) : deriv (σ p m) x≠0 := by
  obtain ⟨b,hb,hd,_⟩ := v.domain h.toBay h.trace
  rw [σ,FourCycles.Confinement.delta_eq hr.ray hr.zero,sub_ne_zero]
  rcases lt_or_ge x v.hi with hi|hi
  · exact (ChamberInputs.DriveTest.simple_pair hb hd hr v.right hi).1
  exact (ChamberInputs.DriveTest.simple_pair hb hd v.left hr (v.lt.trans_le hi)).2

theorem below (h : Bay p) (hb : Below p) (ht : p.R p.A≤0) {n : Plane}
    (he : p.field.eval n=0) (hy : n.2<0) : Tests.Clean p.field n := by
  let u := p.flipConjugacy h.A.ne'
  have hp := h.flip
  have hr : 0<p.flipped.R p.flipped.A := by
    rw [p.flipped_R h.A.ne',show -p.A*p.flipped.A= -1 by unfold Params.flipped;field_simp [h.A.ne']]
    exact div_pos (hb _ ⟨le_rfl,by norm_num⟩) (sq_pos_of_pos h.A)
  have hn : p.flipped.R (-1)≤0 := by
    rw [p.flipped_R h.A.ne',neg_mul_neg,mul_one]
    exact div_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)
  have hg : 0<(u.map n).2 := div_pos (neg_pos.mpr hy) h.A
  have hh : Strict p.flipped.field (u.map n) := by
    intro G hG P x hP
    by_contra! hz
    obtain ⟨b,hb',_,hb''⟩ := Two.necessary hp.range hp.q hp.k hp.gap hr
      (Tests.sides hp.range (u.equilibrium he) hg hP.1 hG).1 hP hz
    exact hn.not_gt (hr.trans (Two.asymmetric hb' hb''))
  have hu : ContDiff ℝ 3 u.map := by change ContDiff ℝ 3 p.flipPoint;unfold Params.flipPoint;fun_prop
  exact Tests.Clean.pull u hu hh.clean

theorem Pair.valid (h : Strong p m) (v : Pair p m) : model p∈U := by
  obtain ⟨n,he,hn⟩ := h.ends
  apply he.regular h.cold.ne hn.ne
  intro hr
  obtain ⟨G,Q,x,hq,hd⟩ := (Return.neutral_iff_return _).mp hr
  rcases he.surrounds hq.1 with hs|hs
  · have hq' : FourCycles.ReturnAt p.field G Q x := by rw [←spec];exact hq
    let w : Two.Neutral p := ⟨m,G,Q,x,h.high,h.zero,hs,hq',hd⟩
    obtain ⟨t,ht⟩ := w.touch
    exact v.simple h ht.1 ht.2
  obtain ⟨b,hb,hb',_⟩ := v.domain h.toBay h.trace
  have hf : p.R p.A≤0 := by
    rw [(Two.levels hb).1]
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos hb') (add_pos h.A b.S_pos)).le
  exact below h.toBay h.down hf ((Ascend.evalu _ _).trans he.bot) he.low G hs Q x (by rw [←spec];exact hq) hd
end Chambers.Fence.Port