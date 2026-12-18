import AscendDuetUnmixed261

/-! Positive outward displacement beyond every crossing in a
    strong source nest.  We use this open sign test without any
    simplicity hypotheses on its crossings. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement Restoration One.Stable
open Bautin (model)
variable {p : Params} {m : Plane} {a c R : ℝ} {b : Positive.Profile}

abbrev D (p : Params) (m : Plane) := Confinement.delta p.field m
def Span (p : Params) (m : Plane) (x y : ℝ) := ∀t∈Icc x y,HasRay p.field m t
def Free (p : Params) (m : Plane) (R : ℝ) := ∀t, Cross p m t → t<R

structure Bare (p : Params) (m : Plane) (c R : ℝ) : Prop extends Band p where
  beta : 0≤p.β
  trace : 0<p.field.trace m
  cross : Cross p m c
  rise : 0≤deriv (D p m) c
  ret : Span p m c R
  out : 0<D p m R
  all : Free p m R

theorem span_cont (he : p.field.eval m=0) (h : Span p m c R) : ContinuousOn (D p m) (Icc c R) :=
  fun x hx => (((h x hx).regular he).1.sub analyticAt_id).continuousAt.continuousWithinAt

theorem bare (h : Band p) (hb : 0≤p.β) (he : p.field.eval m=0) (hy : 0<m.2) (hs : 0<p.field.trace m)
    (ha : a<R) (hr : Span p m a R) (hu : D p m a≤0) (hv : 0<D p m R) (hm : Free p m R) :
    ∃c,Bare p m c R := by
  have hf : ∀ x∈Icc a R,AnalyticAt ℝ (D p m) x := fun x hx => ((hr x hx).regular he).1.sub analyticAt_id
  obtain ⟨x,hx,hz,hd⟩ := find_cross true ha hf ⟨hu,hv.le⟩
  exact ⟨x,h,hb,hs,⟨he,hy,hr x hx,sub_eq_zero.mp hz⟩,hd,fun y hy => hr y ⟨hx.1.trans hy.1,hy.2⟩,hv,hm⟩

theorem Bare.above (h : Bare p m c R) : p.A<m.2 := by
  have ht := h.trace
  rw [Params.mark_trace h.toLargerSide.hp h.cross.pos h.cross.zero,Params.h,div_pos_iff_of_pos_right h.cross.pos] at ht
  exact sub_pos.mp (pos_of_mul_pos_left ht (by linarith [h.cross.pos]))

theorem Bare.box (h : Bare p m c R) : ∃b,FullBox p b := by
  obtain ⟨G,P,r,hG,hm,hP,hn⟩ := middle h.cross h.rise
  have hv := strong_orbit hP.periodic h.cross.zero (horiz p) h.trace.ne' hm
  have ha : m∈p.field.marks := ⟨G,hv⟩
  have hw := h.toLargerSide
  obtain ⟨b,hb⟩ := ChamberInputs.larger_represents h.pos h.left (sub_pos.mpr h.right) h.theta h.beta
    ((Saddle.regular_nest hw.hp h.cross.pos).matched ha)
  have hd : 0<b.d := by
    rcases Params.sign_of_upper_mark hw.hp h.cross.pos ha with ht|ht|ht
    · exact (h.trace.not_gt ht.1).elim
    · exact (h.trace.ne' ht.1).elim
    have hs := mul_neg_of_pos_of_neg (add_pos zero_lt_one h.pos) ht.2
    rw [hb.shift_eq] at hs
    exact pos_of_mul_neg_right (neg_of_mul_neg_left hs (add_pos h.pos b.S_pos).le) (neg_nonpos.mpr b.u_pos.le)
  obtain ⟨hs,_,hv⟩ := ChamberInputs.positive_source_domain hw.hp hb hd hG hP hn
  have hr : p.A≤b.ρ := by unfold Positive.Profile.d at hd;rw [hb.A] at hd;linarith
  refine ⟨b,hb,hr,by rw [←One.cutoff_eq hb];exact hs.le,?_⟩
  rcases hv with hv|⟨h₁,_,h₂,h₃⟩
  · exact .inl (Box.of_domain hb hd hv)
  exact .inr ⟨h₁,h₂.le,h₃.le⟩

theorem Bare.short (h : Bare p m c R) (hb : FullBox p b) : Short p := by
  obtain ⟨G,P,r,hG,hm,hP,hn⟩ := middle h.cross h.rise
  exact fun _ hy => hb.projection hG hP hn h.cross.zero h.above.le hm hy

theorem Bare.after (h : Bare p m c R) (ht : Free p m a) (ha : Span p m c a) : 0<D p m a := by
  by_contra! hn
  rcases le_total a R with hi|hi
  · have hu : Span p m a R := fun y hy => h.ret y ⟨(ht c h.cross).le.trans hy.1,hy.2⟩
    obtain ⟨x,hx,h₀⟩ := intermediate_value_Icc hi (span_cont h.cross.zero hu) ⟨hn,h.out.le⟩
    exact (ht _ ⟨h.cross.zero,h.cross.pos,hu x hx,sub_eq_zero.mp h₀⟩).not_ge hx.1
  have hu : Span p m R a := fun y hy => ha y ⟨(h.all c h.cross).le.trans hy.1,hy.2⟩
  obtain ⟨x,hx,h₀⟩ := intermediate_value_Icc' hi (span_cont h.cross.zero hu) ⟨hn,h.out.le⟩
  exact (h.all _ ⟨h.cross.zero,h.cross.pos,hu x hx,sub_eq_zero.mp h₀⟩).not_ge hx.1

end Chambers.Ascend.Duets
