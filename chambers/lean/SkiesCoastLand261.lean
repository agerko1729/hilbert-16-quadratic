import SkiesCoastClean261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {s t:ℝ}
theorem low_J (h:w.Roots) (hu:test w≤0):J w<0:=by
  unfold J
  linarith only [one_div_pos.mpr (posU h),le_of_not_gt (mt (gapJ h).mpr hu.not_gt)]
theorem low_delta (h:w.Roots) (hu:test w≤0) (ht:Weak w):(lo w).δ<0:=by
  rw [low_val h,ht,mul_zero,zero_add]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos h.hC (posB h)) (posU h)) (low_J h hu)
theorem void_of (h:w.Roots) (ht:Weak w) (hs:Fence.Strict (field w.f) w.q)
    (hn:∀ᶠ t in 𝓝[<] (0:ℝ),¬Wake (atRate w t)):Void w:=by
  have hh:=wraps h (weak_turn h ht)
  have he:=hs.clean.no_neutral hh
  intro G hG
  have hm:G∈(field w.f).nest w.q:=⟨Return.orbit_isolated he hG,(field_eval _ _).trans h.zn.2.1,hh G hG⟩
  have hv:1≤((field w.f).nest w.q).encard:=one_le_encard_iff_nonempty.mpr ⟨G,hm⟩
  have hk:Tendsto (fun t=>((atRate w t).f,w.q)) (𝓝[<] (0:ℝ)) (𝓝 (w.f,w.q)):=
    ((weak_limit h ht).prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,hq⟩:=(hn.and (hk.eventually (nest_lower' he w.q))).exists
  have hz:=(at_roots h t).zn.2.1
  obtain ⟨K,hK⟩:=one_le_encard_iff_nonempty.mp (hv.trans (hq hz))
  exact ht ⟨K,hK.1.1,hK.2.2,hz⟩

structure Land (w:Data):Prop where
  roots:w.Roots
  weak:Weak w
  south:test w≤0
  ridge:0≤H w
theorem Land.ell (h:Land w):ell w<0:=by
  rw [coeff h.roots]
  apply mul_neg_of_pos_of_neg (mul_pos h.roots.hC (span_pos h.roots))
  rcases h.ridge.eq_or_lt with he|he
  · rw [L,←he];norm_num
  exact neg_higher h.roots he (low_J h.roots h.south).le
theorem Land.void (h:Land w):Void w:=by
  have hd:=low_delta h.roots h.south h.weak
  apply void_of h.roots h.weak
  · apply strict h.roots (lo w) h.weak.le
    exact mul_nonpos_of_nonneg_of_nonpos h.ridge (mul_nonpos_of_nonneg_of_nonpos zero_le_one hd.le)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rintro ⟨G,hG⟩
  rcases strong (at_roots h.roots t) (at_neg h.roots ht) hG with he|he
  · exact h.south.not_gt he.1
  exact h.ridge.not_gt (sub_neg.mpr he.2.1)
theorem Land.clean (h:Land w):Hopf.Clean w.f w.q:=by
  rcases h.south.lt_or_eq with hu|hu
  · exact unburdened h.roots h.weak hu h.void (mul_pos_of_neg_of_neg h.ell
      (m_neg h.roots h.weak.le (h.roots.hC.trans_le (sub_nonneg.mp h.ridge))))
  have hd:=low_delta h.roots h.south h.weak
  have he:=Mast.delta_diff w
  rw [hu,mul_zero,sub_eq_zero] at he
  exact void_clean h.roots h.weak h.void (sealed h.roots (weak_turn h.roots h.weak) hd (he.symm.trans_lt hd))
theorem lift_clean (h:w.Roots) (hs:s≠0) (hl:ell w≠0) (hw:Hopf.Clean w.f w.q):Lifted s w:=by
  apply raised h (weak_turn h hw.trace) hs (by rw [hw.trace,mul_zero]) (fun _=>hl) _ hw.nocircuit
  exact Capture.nonneutral_of_hyperbolic (fun G hG=>by
    obtain ⟨_,_,hz,_⟩:=Lift.of_periodic hG;exact (hw.no_orbit _ _ hz).elim)
theorem Land.lift (h:Land w):Lifted 1 w:=lift_clean h.roots one_ne_zero h.ell.ne h.clean
end Chambers.Skies.Median.Coast