import SpokeBirth261
import EmptySingle261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair}
private theorem h₁ : (1:ℝ)^2=1 := by norm_num
structure Responsive (a : Pair) : Prop extends RailData a where
  deg : Chambers.delta (a.form 0)<0
  side : 0<a.β
  trap : Flank.Caller (a.form (-a.β)) (1,0)

theorem Responsive.nonpos (ha : Responsive a) : a.quantity≤0 := by
  by_contra! hm
  obtain ⟨k,hk,hv⟩ := magnitude ha.good
  have hn : a.swing.quantity<0 := by
    apply (negative_iff ha.toRailData.swing.good).mp
    rw [swing_criterion,hv]; exact neg_neg_of_pos (mul_pos hk hm)
  have hs : tr (a.swing.form a.β) (1,0)=0 := by simp [rate,swing]
  have ht : 0<tr (a.swing.form a.β) (-1,0) := by simp [rate,swing];linarith only [ha.side]
  have hneg : Hopf.first (a.swing.form a.β) (1,0)<0 := by simpa [quantity,swing] using hn
  have hd : angularTag (a.swing.form a.β)=1 := by
    have he : Chambers.delta (a.swing.form a.β)=Chambers.delta (a.form 0) := by
      simp [Chambers.delta,Binary.delta,Pair.swing,form];ring
    change (if 0<Chambers.delta (a.swing.form a.β) then 3 else 1)=1
    rw [he,ite_eq_right ha.deg.not_gt]
  have h := ha.toRailData.swing.clean hd hs ht hneg
  have hc := h.near (Hopf.cubic (a.swing.root h₁) hs (a.swing.regular_axis ha.toRailData.swing.good h₁) hneg.ne)
  have hl : Tendsto (fun t : ℝ => a.form (t-a.β)) (𝓝[>] (0:ℝ)) (𝓝 (a.form (-a.β))) := by
    have hr : Continuous (fun t : ℝ => a.form (t-a.β)) := a.cont.comp (continuous_id.sub continuous_const)
    simpa only [zero_sub] using (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hr : Tendsto (fun t : ℝ => (a.swing.form (-(t-a.β)),((1,0):Plane))) (𝓝[>] (0:ℝ))
      (𝓝 (a.swing.form a.β,((1,0):Plane))) := by
    have hk : Continuous (fun t : ℝ => a.swing.form (-(t-a.β))) :=
      a.swing.cont.comp (continuous_id.sub continuous_const).neg
    have hh := (hk.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simp only [zero_sub,neg_neg] at hh
    exact hh.prodMk_nhds tendsto_const_nhds
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu,hz⟩ := (hh.and ((hl.eventually ha.trap).and (hr.eventually hc))).exists
  have hw : 0<tr (a.form (t-a.β)) (1,0) := by rw [axis_trace];exact ht
  have hi := ha.toRailData.inf (t-a.β)
  have ha' := hu (a.root h₁) hw (a.regular_axis ha.good h₁)
    (Zeros.finite (leading_of_good_infinity hi.1) (ha.toRailData.simple _))
  have hp := ha'.rev.push (a.swing_push _)
  rw [unmoved] at hp
  have hh : tr (a.swing.form (-(t-a.β))) (1,0)<0 := by rw [swing_rate];exact neg_neg_of_pos hw
  obtain ⟨G,hG,_⟩ := hp.showUp.resolve_left (by rw [field_trace];exact hh.ne)
  obtain ⟨z,T,hz',_⟩ := Lift.of_periodic hG
  have he := (hz (a.swing.root h₁)).1 (mul_pos_of_neg_of_neg hh hneg)
  exact (noOrbit_iff_empty he.1).mpr he z T hz'

theorem Responsive.near (h : Responsive a) : ∀ᶠ t in 𝓝 (0:ℝ),Responsive (a.steer t) := by
  have hc : Continuous (fun t:ℝ => (a.steer t).cross) := by unfold cross steer;fun_prop
  have hd : Continuous (fun t:ℝ => Chambers.delta ((a.steer t).form 0)) := by
    unfold Chambers.delta Binary.delta; simp [form,steer];fun_prop
  have hb : Continuous (fun t:ℝ => (a.steer t).β) := by unfold steer;fun_prop
  have hk : Continuous (fun t:ℝ => (a.steer t).form (-(a.steer t).β)) := by
    apply continuous_pi;intro i;fin_cases i <;>simp [form,steer] <;>fun_prop
  have he := (hk.tendsto 0)
  rw [steer_zero] at he
  have hu : ∀ᶠ f in 𝓝 (a.form (-a.β)), Flank.Caller f (1,0) := eventually_eventually_nhds.mpr h.trap
  filter_upwards [hc.continuousAt.eventually_const_lt (show 0<(a.steer 0).cross by rw [steer_zero];exact h.cross),
    hd.continuousAt.eventually_lt_const (show Chambers.delta ((a.steer 0).form 0)<0 by rw [steer_zero];exact h.deg),
    hb.continuousAt.eventually_const_lt (show 0<(a.steer 0).β by rw [steer_zero];exact h.side),
    he.eventually hu] with t hc hd hb hw using ⟨⟨h.good,h.skew,hc,hd.ne⟩,hd,hb,hw⟩

theorem Responsive.strict (h : Responsive a) : a.quantity<0 := by
  refine h.nonpos.lt_of_ne fun he => ?_
  obtain ⟨d,hd,hq⟩ := h.toRailData.slope_first he
  have hu : Tendsto (fun t:ℝ=>d*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hk : Continuous (fun t:ℝ=>d*t) := by fun_prop
    simpa only [mul_zero] using (hk.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hr⟩ := (hv.and (hu.eventually h.near)).exists
  have hl := hr.nonpos
  rw [hq,←mul_assoc] at hl
  exact hl.not_gt (mul_pos (mul_self_pos.mpr hd) ht)
end Chambers.Twin.Pair