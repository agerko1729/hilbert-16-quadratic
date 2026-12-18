import ShiftTwist261

/-! At an attracting simple weak mark, an anchored guard at
the companion source would yield two same-sign occupied marks. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {e : ℝ}

theorem RailData.near_twist (h : a.RailData) : ∀ᶠ v in 𝓝 (0:ℝ), (a.twist v).RailData := by
  have hd := (continuous_delta.comp (a.continuous_twist 0)).tendsto 0
  simp only [Function.comp_apply,zero_twist] at hd
  filter_upwards [hd.eventually (eventually_ne_nhds h.delta)] with v hv
  refine ⟨h.good,h.skew,?_,((a.twist v).delta_eq _ 0).trans_ne hv⟩
  rw [show (a.twist v).cross=a.cross by unfold Pair.cross twist;ring]
  exact h.cross

theorem RailData.first_no_other (h : a.RailData) (ht : tr (a.form e) (1,0)=0)
    (hb : 0<tr (a.form e) (-1,0)) (hf : Hopf.first (a.form e) (1,0)<0) :
    Absent (a.form e) (-1,0) := by
  apply absent h.good (by norm_num) hb.ne'
  intro K hg hs
  have hi : (1:ℝ)^2=1 := by norm_num
  obtain ⟨R,hR,hh⟩ := Hopf.cubic (a.root hi) ht (a.regular_axis h.good hi) hf.ne
  have hc : Tendsto (a.twisted e) (𝓝 (0:ℝ)) (𝓝 (a.form e)) := by
    simpa only [zero_twist] using (a.continuous_twist e).tendsto 0
  have hr : ∀ᶠ v in 𝓝 (0:ℝ),0<tr (a.twisted e v) (-1,0) := by
    have he : Continuous (fun f => tr f (-1,0)) := by unfold tr;fun_prop
    exact hc.eventually (he.continuousAt.eventually_const_lt hb)
  obtain ⟨v,hv,hd,ht',hG⟩ := (eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)) |>.and
    ((h.near_twist.and (hr.and ((hc.prodMk_nhds tendsto_const_nhds).eventually (hh R hR)))).filter_mono
      nhdsWithin_le_nhds)).exists
  change 0<v at hv
  have ha : 0<tr (a.twisted e v) (1,0) := by
    rw [Pair.twisted,(a.twist v).rate]
    rw [a.rate] at ht
    have hh := mul_pos hv h.good.halfpos
    unfold lower twist half at *
    linarith only [hh,ht]
  obtain ⟨G,hG,_⟩ := (hG ((a.twist v).root hi)).2 (mul_neg_of_pos_of_neg ha hf)
  have hu : Tests.At (a.twisted e v) (1,0) := ⟨(a.twist v).root hi,(a.twist v).regular_axis hd.good hi,
    .inr ⟨G,hG.1.1.1,hG.1.2.2⟩⟩
  have hp := h.twisted hb hg hs hv ht' hd
  exact (Duplex.opposed hu hp (by norm_num) (hd.inf _).1 (hd.inf _).2 ha.ne' ht'.ne').not_ge
    (mul_pos ha ht').le
end Chambers.Twin.Pair