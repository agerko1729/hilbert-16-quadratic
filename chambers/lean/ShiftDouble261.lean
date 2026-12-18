import ShiftWeak261

/-! Before the marked trace reaches zero the old period keeps
trapping on the whole compact radial disk. This remains true for a
small variable shear moving the two traces in opposite directions. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {e t : ℝ}

theorem twisted_rate (a : Pair) (t u : ℝ) :
    tr (a.twisted t u) (1,0)=tr (a.form t) (1,0)+u*a.half := by
  rw [twisted,(a.twist u).rate,a.rate]
  unfold lower twist half
  ring

theorem Rider.tilted (h : a.Rider e 1) (ht : t<e) (ht' : 0≤tr (a.form t) (1,0)) :
    ∀ᶠ v in 𝓝[>] (0:ℝ),Tests.At (a.twisted t v) (1,0) := by
  have hi := h.sign
  let r := a.rail h.good h.skew hi e
  obtain ⟨G,hG,_,hS⟩ := h.moved.1
  have hg := periodic_guard (h.rotor le_rfl h.source.le) (mark_index h.good hi e) hG.1 hS
  have hr := RegularRim.of_orbit hG.1
  obtain ⟨M,hM⟩ := (hg.compact_inner.image r.contL).bddAbove
  have hn : ∀ᶠ v in 𝓝 (0:ℝ),v*M<e-t :=
    (show Continuous (fun v => v*M) by fun_prop).continuousAt.eventually_lt_const (by simpa using sub_pos.mpr ht)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,h.toRailData.near_twist.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with v hn hq hv
  change 0<v at hv
  let b := a.twist v
  let d := a.lower t v
  have hk (p : Plane) (hp : p ∈ closure (inner G)) :
      ∃ s : ℝ,0<s ∧ vel (a.atMark 1 e) p=vel (b.atMark 1 d) p+(0,s*p.2) := by
    have hp' : r.L p ≤ M := hM (mem_image_of_mem _ hp)
    refine ⟨(e-t)-v*(r.L p-a.half),?_,?_⟩
    · linarith only [hn,mul_le_mul_of_nonneg_left hp' hv.le,mul_pos hv h.good.halfpos]
    rw [a.spec hi,b.spec hi]
    ext <;> simp [b,d,twist,lower,r,rail,Rail.L,Rail.S];ring
  have hz : vel (b.atMark 1 d) 0=0 := by
    rw [←base hi,(b.frame hi d).forward,b.root hi,act_zero,base hi]
  have hs : 0<tr (b.atMark 1 d) 0 := by
    rw [mark_trace hi]
    change 0<tr (a.twisted t v) (1,0)
    rw [twisted_rate]
    exact add_pos_of_nonneg_of_pos ht' (mul_pos hv h.good.halfpos)
  have hm := r.reaches hg (fun p hp he => (hr p hp he).elim) (a.good_axis h.good hi e) hk hz
    (mark_index hq.good hi d) hs (by rw [mark_trace hi];exact h.source)
    (h.toRailData.mark_finite hi e) (hq.mark_finite hi d)
  have ha := hm.push (b.frame hi d).inverse
  rw [←base hi,act_add,inv_act _ _ (b.frame hi d).nonsingular] at ha
  simpa only [Pair.twisted,b,d,add_neg_cancel_right] using ha

theorem Rider.source_clear (h : a.Rider e 1) (ht : t<e) (h₁ : 0≤tr (a.form t) (1,0))
    (h₂ : 0<tr (a.form t) (-1,0)) : Absent (a.form t) (-1,0) := by
  apply Pair.absent h.good (by norm_num) h₂.ne'
  intro K hg hs
  have hh : ∀ᶠ v in 𝓝 (0:ℝ),0<tr (a.twisted t v) (-1,0) := by
    have he : Continuous (fun f => tr f (-1,0)) := by unfold tr;fun_prop
    apply (he.comp (a.continuous_twist t)).continuousAt.eventually_const_lt
    simpa only [Function.comp_apply,zero_twist] using h₂
  obtain ⟨v,hv,hp,hd,ht'⟩ := (eventually_mem_nhdsWithin.and ((h.tilted ht h₁).and
    ((h.toRailData.near_twist.and hh).filter_mono nhdsWithin_le_nhds))).exists
  change 0<v at hv
  have ha : 0<tr (a.twisted t v) (1,0) := by
    rw [twisted_rate];exact add_pos_of_nonneg_of_pos h₁ (mul_pos hv h.good.halfpos)
  have hq := h.toRailData.twisted h₂ hg hs hv ht' hd
  exact (Duplex.opposed hp hq (by norm_num) (hd.inf _).1 (hd.inf _).2 ha.ne' ht'.ne').not_ge (mul_pos ha ht').le

end Chambers.Twin.Pair