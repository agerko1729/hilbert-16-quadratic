import AscendEachGood261

/-! Disorder in a contracting nest occurs only in the
    strongly asymmetric range of the larger chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {x : U} {m : Plane} {b : Positive.Profile} {c : ℝ}

theorem Plank.slack (h : Plank p b) : OneEach.slack p=b.u*(b.s-b.d) := by
  rw [slack_eq h.band.toLargerSide]
  unfold Params.α Params.β
  rw [(Fence.Two.levels h.toRepresents).1,(Fence.Two.levels h.toRepresents).2]
  have := h.band.pos
  unfold Positive.Profile.d Positive.Profile.s
  rw [h.A]
  field_simp;ring

theorem Plank.short (h : Plank p b) (hc : p.k≤p.A*(1+p.q)) : Short p := by
  intro y hy
  let w := h.band.toLargerSide
  have hA := w.pos
  have hq := w.left
  have hk := sub_pos.mpr w.right
  have hn : 0≤N p y := by
    rcases le_total 1 p.A with ha|ha
    · have hr := sub_nonneg.mpr ha
      have hs := hy.1
      unfold N;positivity
    have he : 4*p.q*N p y=(1+p.q)*(2*p.q*y+(1-p.q)*(p.A-1))^2+
        (1-p.q)*(1+p.q-p.A*(1-p.q))*(p.A*(1+p.q)-(1-p.q)) := by unfold N;ring
    have hv : 0≤p.A*(1+p.q)-(1-p.q) := sub_nonneg.mpr hc
    have ht : 0≤1+p.q-p.A*(1-p.q) := by linarith only [ha,hq,mul_pos hA hq]
    apply nonneg_of_mul_nonneg_right _ (show 0<4*p.q by positivity)
    rw [he];positivity
  rw [decomposition w.hp hy.1.ne',h.correction_eq]
  have hl := sub_pos.mpr hy.2
  have hh := hy.1
  exact sub_pos.mpr (lt_of_lt_of_le
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (sub_neg.mpr (hy.2.trans_le h.upper)))
      (add_pos hh b.S_pos)) (by positivity))

structure Alarm (p : Params) (m : Plane) (c : ℝ) : Prop where
  band : Band p
  plank : ∃b,Plank p b
  above : p.A<m.2
  cross : Cross p m c
  rise : 0≤deriv (D p m) c

theorem Close.alarm (h : Close x p) (hd : Danger p) : ∃m r,Alarm p m r := by
  obtain ⟨m,r,ha,hv,he⟩ := hd
  exact ⟨m,r,h.band,h.plank,ha,hv,he.ge⟩

theorem Alarm.hot (h : Alarm p m c) : 0<p.field.trace m := by
  rw [Params.mark_trace h.band.toLargerSide.hp h.cross.pos h.cross.zero,Params.h]
  exact div_pos (mul_pos (sub_pos.mpr h.above) (by linarith only [h.cross.pos])) h.cross.pos

theorem Alarm.bounds (h : Alarm p m c) : 0<slack p ∧ ∃b,FullBox p b := by
  obtain ⟨G,P,r,hG,hm,hP,hn⟩ := middle h.cross h.rise
  have ht := h.hot
  have hv := strong_orbit hP.periodic h.cross.zero (horiz p) ht.ne' hm
  have ha : m∈p.field.marks := ⟨G,hv⟩
  have hw := h.band.toLargerSide
  obtain ⟨b,hb⟩ := h.plank
  have hd : 0<b.d := by
    rcases Params.sign_of_upper_mark hw.hp h.cross.pos ha with hu|hu|hu
    · exact (ht.not_gt hu.1).elim
    · exact (ht.ne' hu.1).elim
    have hs := mul_neg_of_pos_of_neg (add_pos zero_lt_one hw.pos) hu.2
    rw [hb.shift_eq] at hs
    exact pos_of_mul_neg_right (neg_of_mul_neg_left hs (add_pos hw.pos b.S_pos).le) (neg_nonpos.mpr b.u_pos.le)
  obtain ⟨hs,hc,hv⟩ := ChamberInputs.positive_source_domain hw.hp hb.toRepresents hd hG hP hn
  have hr : b.d<b.s := lt_of_not_ge (fun h => hc (b.criterion_of_le h))
  refine ⟨hb.slack.symm ▸ mul_pos b.u_pos (sub_pos.mpr hr),b,hb.toRepresents,hb.upper,
    by rw [←One.cutoff_eq hb.toRepresents];exact hs.le,?_⟩
  rcases hv with hv|⟨h₁,_,h₂,h₃⟩
  · exact .inl (Box.of_domain hb.toRepresents hd hv)
  exact .inr ⟨h₁,h₂.le,h₃.le⟩

theorem Alarm.box (h : Alarm p m c) : ∃b,FullBox p b := h.bounds.2

theorem tall (w : Band p) (h : FullBox p b) : 2/3<p.q ∧ p.A<2 := by
  have hs := w.maxS h
  have ht : (1+2*One.index p)^2<4 := h.cutoff.trans_lt hs
  have hk : One.index p<1/2 := by nlinarith only [ht]
  have hu := (div_lt_iff₀ w.left).mp hk
  unfold Params.k at hu
  have hq : 2/3<p.q := by linarith only [hu]
  have hv := h.ceiling_strength w.toLargerSide
  unfold Focused.strength at hv
  exact ⟨hq,by nlinarith only [hv,hq,mul_pos w.pos (sub_pos.mpr hq)]⟩

theorem Alarm.short (h : Alarm p m c) (hb : FullBox p b) : Short p := by
  obtain ⟨G,P,r,hG,hm,hP,hn⟩ := middle h.cross h.rise
  exact fun _ hy => hb.projection hG hP hn h.cross.zero h.above.le hm hy

theorem Close.calm (h : Close x p) (hn : slack p≤0 ∨ p.q≤2/3 ∨ 2≤p.A) : ¬Danger p := by
  intro he
  obtain ⟨m,r,hr⟩ := h.alarm he
  obtain ⟨hv,b,hb⟩ := hr.bounds
  obtain ⟨hq,ha⟩ := tall h.band hb
  rcases hn with hn|hn|hn
  · exact hv.not_ge hn
  · exact hq.not_ge hn
  exact ha.not_ge hn

end Chambers.Ascend.Duets.OneEach