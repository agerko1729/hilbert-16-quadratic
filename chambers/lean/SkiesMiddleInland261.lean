import SkiesMiddleGauge261

/-! A circuit touching the finite saddle gives opposite
normal-velocity signs in the two secant charts. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Mast
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (r : Mast w) (h : w.Roots) {q v : Space} {z : ℝ→Space} {N : Network w.f}
    (hn : N.Pivot w.q) (hd : r.δ≠0)
include h hn hd
theorem saddle_iff (hq : q∈N.knots) : r.tick q=0 ↔ 0<q.2 := by
  have hr : Ribbon w.f w.q N.support := .inr ⟨_,hn,rfl⟩
  constructor
  · intro he
    exact (N.isSaddle hq).1.2.lt_of_ne' (fun hv=>r.no_end h hr (N.knot_mem hq) (N.isSaddle hq).2.1 hd hv he)
  intro hp
  rw [tick,r.finite q hp.ne',h.knot_id hq hp,r.fixed h,mul_zero,mul_zero]
theorem ahead (e : N.Track q v z) (ha : 0<r.tick q) (t : ℝ) : 0<r.tick (z t) := by
  have hl := ((r.cTick.tendsto _).comp e.start).eventually (eventually_gt_nhds ha)
  obtain ⟨s,hs,hs'⟩ := ((eventually_lt_atBot t).and hl).exists
  exact r.stays h hn e hd hs hs'.le
theorem behind (e : N.Track q v z) (hb : r.tick v<0) (s : ℝ) : r.tick (z s)<0 := by
  have hr := ((r.cTick.tendsto _).comp e.stop).eventually (eventually_lt_nhds hb)
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop s).and hr).exists
  exact lt_of_not_ge fun he=>ht'.not_gt (r.stays h hn e hd ht he)

theorem oriented (hp : q∈N.knots) (hw : 0<q.2) : ∀x∈N.support,r.σ*r.tick x≤0 := by
  have hq := (r.saddle_iff h hn hd hp).mpr hw
  rcases r.one with ho|ho
  · have hb {a b z} (e : N.Track a b z) (hh : r.tick b≤0) (t : ℝ) : r.tick (z t)<0 := by
      rcases hh.eq_or_lt with hj|hj
      · exact r.comes h hn e hd ((r.saddle_iff h hn hd e.right).mp hj) ho t
      exact r.behind h hn hd e hj t
    have he {b : Space} (h₁ : b∈N.knots) : r.tick b≤0 := by
      by_contra! h₂
      have hh : 0<r.tick q := by
        apply N.propagate (P:=fun p=>0<r.tick p) _ h₁ h₂ hp
        intro a b z e he;exact lt_of_not_ge (fun hj=>(hb e hj 0).not_gt (r.ahead h hn hd e he 0))
      exact hh.ne' hq
    intro x hx
    rw [ho,one_mul]
    rcases hx with hx|⟨a,b,z,e,t,rfl⟩
    · exact he hx
    exact (hb e (he e.right) t).le
  have hb {a b z} (e : N.Track a b z) (hh : 0≤r.tick a) (t : ℝ) : 0<r.tick (z t) := by
    rcases hh.eq_or_lt with hj|hj
    · exact r.goes h hn e hd ((r.saddle_iff h hn hd e.left).mp hj.symm) ho t
    exact r.ahead h hn hd e hj t
  have he {b : Space} (h₁ : b∈N.knots) : 0≤r.tick b := by
    apply N.propagate (P:=fun p=>0≤r.tick p) _ hp hq.ge h₁
    intro a b z e he;exact le_of_not_gt (fun hj=>(hb e he 0).not_gt (r.behind h hn hd e hj 0))
  intro x hx
  rw [ho,neg_one_mul,neg_nonpos]
  rcases hx with hx|⟨a,b,z,e,t,rfl⟩
  · exact he hx
  exact (hb e (he e.left) t).le

theorem reaches (hp : q∈N.knots) (hw : 0<q.2) : 0<r.σ*r.δ := by
  obtain ⟨x,hx,hp'⟩ := r.ray h (.inr ⟨N,hn,rfl⟩)
  have hh := r.oriented h hn hd hp hw _ hx
  unfold tick at hh
  apply lt_of_le_of_ne _ (mul_ne_zero r.ne hd).symm
  apply nonneg_of_mul_nonneg_left _ hp'
  linarith only [hh]

theorem confines (hq : q∈N.support) : 0≤r.σ*r.arc q := by
  by_cases he : ∃x∈N.knots,0<x.2
  · obtain ⟨x,hx,hp⟩ := he
    have hh := r.oriented h hn hd hx hp _ hq
    unfold tick at hh
    apply nonneg_of_mul_nonneg_right _ (r.reaches h hn hd hx hp)
    linarith only [hh]
  have hr : Ribbon w.f w.q N.support := .inr ⟨_,hn,rfl⟩
  apply (r.sign_side h hr _ q hq).le
  exact N.sided_of_order (fun _ _=>r.cTick.continuousAt)
    (fun x hx hh=>he ⟨x,hx,(r.saddle_iff h hn hd hx).mp hh⟩) (fun _ _ _ e _ _=>r.stays h hn e hd)

omit hd in
theorem inland (hp : q∈N.knots) (hw : 0<q.2) : 0≤r.σ*r.δ := by
  by_cases hd : r.δ=0
  · simp [hd]
  exact (r.reaches h hn hd hp hw).le
end Chambers.Skies.Median.Mast