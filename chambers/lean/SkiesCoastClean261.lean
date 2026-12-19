import SkiesCoastVacant261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {s t:ℝ}

theorem few_of (h:w.Roots) (hn:((field w.f).nest w.q).Nonempty) (he:s≠0)
    (hs:∀G P x,FourCycles.ReturnAt (field w.f) G P x→0<s*(deriv P x-1)):Few w.f w.q:=by
  have hb:((field w.f).nest w.q).Subsingleton:=by
    rw [h.spec] at hs ⊢
    rcases lt_or_gt_of_ne he with he|he
    · have hc:Fence.Strict w.profileC.field w.q:=fun G _ P x hr=>sub_neg.mp (neg_of_mul_pos_right (hs G P x hr) he.le)
      exact hc.subsingle (center_level h)
    have hc:Sct.Expels w.profileC.field w.q:=fun G _ P x hr=>sub_pos.mp (pos_of_mul_pos_right (hs G P x hr) he.le)
    exact hc.subsingle (center_level h)
  refine ⟨?_,le_antisymm (encard_le_one_iff_subsingleton.mpr hb) (one_le_encard_iff_nonempty.mpr hn)⟩
  rw [Return.neutral_iff_return]
  rintro ⟨G,P,x,hr,hd⟩
  have ht:=hs G P x hr
  rw [hd,sub_self,mul_zero] at ht;exact ht.false

theorem detunes (s:ℝ) (hs:s≠0):∃ᶠ t in 𝓝 (0:ℝ),t*s<0:=by
  rcases hs.lt_or_gt with hn|hp
  · exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).mono
      (fun _ ht=>mul_neg_of_pos_of_neg ht hn)).frequently.filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ t in 𝓝[<] (0:ℝ),t<0 from self_mem_nhdsWithin).mono
    (fun _ ht=>mul_neg_of_neg_of_pos ht hp)).frequently.filter_mono nhdsWithin_le_nhds
theorem weak_limit (h:w.Roots) (ht:Weak w):Tendsto (fun t=>(atRate w t).f) (𝓝 0) (𝓝 w.f):=by
  have hg:=(continuous_rate h).tendsto 0
  simpa only [weak_zero h ht] using hg
theorem void_clean (h:w.Roots) (ht:Weak w) (hv:Void w) (he:¬circuit w.f):Hopf.Clean w.f w.q:=
  ⟨h.zn.2.1,h.marked.2.1.2,ht,h.regular_roots,h.chart.infty.1,he,fun _ _ hz=>hv _ hz.projects,
    fun q hz hd ht'=>weak_unique h (weak_turn h ht) q ⟨hz,hd,ht'⟩⟩
theorem unburdened (h:w.Roots) (ht:Weak w) (hu:test w<0) (hv:Void w) (hs:0<ell w*w.m):
    Hopf.Clean w.f w.q:=by
  have he:=left_ne_zero_of_mul hs.ne'
  have hp:=(weak_limit h ht).eventually (nearby_orbits h ht hu hv hs)
  obtain ⟨t,ht',hg⟩:=((detunes (ell w) he).and_eventually hp).exists
  have hr:=at_roots h t
  have hh:tr (atRate w t).f w.q*ell w<0:=
    neg_of_mul_neg_right (by rwa [←mul_assoc,at_rate h]) h.hC.le
  obtain ⟨hn,hk⟩:=hg hr.zn.2.1 (horiz hr) hh
  exact void_clean h ht hv (unknotted h ht hu (left_ne_zero_of_mul ht'.ne) (few_of hr hn he hk))
end Chambers.Skies.Median.Coast