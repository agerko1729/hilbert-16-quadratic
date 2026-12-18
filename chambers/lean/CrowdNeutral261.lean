import CrowdPressure261

/-! The cold side has no upper orbit. Thus a tangential
perturbation which would lift a weak contact there is impossible. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open FourCycles (Params)
open FourCycles.Confinement (disk_return horiz HasRay)
open FourCycles.One.Stable (Cross)
open Two (Bay model σ spec asRaw)
open Ascend (vertex Focused fit base gapD)
variable {p : Params} {m : Plane} {L x : ℝ}

theorem cannot_rise (h : Bay p) (hu : Full (model p)) (hα : 0<p.α) (he : p.field.eval m=0)
    (hy : 0<m.2) (hlr : L<x) (hr : ∀z∈Icc L x,HasRay p.field m z)
    (hl : σ p m L<0) (hx : 0<σ p m x) : False := by
  have hc : ContinuousOn (σ p m) (Icc L x) := fun z hz =>
    (((hr z hz).regular he).1.sub analyticAt_id).continuousAt.continuousWithinAt
  obtain ⟨z,hv,hw⟩ := intermediate_value_Ioo hlr.le hc ⟨hl,hx⟩
  have v : Cross p m z := ⟨he,hy,hr _ (Ioo_subset_Icc_self hv),sub_eq_zero.mp hw⟩
  have ht : p.field.trace m≠0 := fun hh => hα.ne' (Ascend.vertex_eq h.ascend he hy hh).2
  have hn := Ascend.strong_orbit v.periodic he (horiz p) ht v.surrounds
  rcases Params.sign_of_upper_mark h.range hy ⟨_,hn⟩ with hi|hi|hi
  · apply absent h.oval zero_lt_one hu ((Ascend.evalu _ _).symm.trans he) hy
      ((Ascend.trace _ _).symm.trans_lt hi.1)
    apply carries_iff.mpr
    rw [show field (asRaw p).make=p.field from spec p]
    exact ⟨_,v.periodic,v.surrounds⟩
  · exact ht hi.1
  exact hα.not_ge hi.2.le

theorem forbid (h : Bay p) (hf : Focused p) (hu : Full (model p)) (hs : SimpleZeros (model p))
    (hx : Two.Touch p (vertex p) x) : False := by
  have hz : vel (model p) (vertex p)=0 := (Ascend.evalu _ _).symm.trans hf.zero
  have ht : tr (model p) (vertex p)=0 := (Ascend.trace _ _).symm.trans hf.weak
  have hd : 0<det (model p) (vertex p) := by rw [←field_det,spec];exact hf.positive
  have hn := negative_first (p:=asRaw p) ⟨h.oval,zero_lt_one,hu⟩ hs hz h.A ht hd
  obtain ⟨L,hL,hlo⟩ := Ascend.negative_test hz ht hd hn hx.1.ray.pos
  have hall (r : ℝ) (hr : r∈Icc L x) : HasRay (field (model p)) (vertex p) r := by
    rw [spec]
    exact disk_return hx.1.periodic hx.1.surrounds hf.zero (horiz p) hx.1.ray.pos hx.1.launch_mem r
      ⟨hL.1.trans_le hr.1,hr.2⟩
  obtain ⟨hc,hw⟩ := Port.uniform (w:=(model p,vertex p)) hz hall
  obtain ⟨a,he,hr,ha,_⟩ := Ascend.branch (p:=p) (v:=base p) (b:=vertex p) h.range.2.2.2 h.A hf.zero hf.positive
  let g (u : ℝ) := fit p (arc p u)
  let b (u : ℝ) := a (arc p u)
  have hv : Tendsto (arc p) (𝓝[>] (0:ℝ)) (𝓝 (base p)) := by
    rw [←start hf]
    exact (show Continuous (arc p) by unfold arc Ascend.ceiling;fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun u => model (g u)) (𝓝[>] (0:ℝ)) (𝓝 (model p)) :=
    (Ascend.fit_cont p).continuousAt.tendsto.comp hv
  have hb : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 (vertex p)) := by rw [←he];exact hr.continuousAt.tendsto.comp hv
  have hp := hm.prodMk_nhds hb
  have hh : Hopf.displacement (model p,vertex p) L<0 := by rw [Hopf.displacement,spec];exact hlo
  have ho : gapD p a (x,arc p 0)=0 := by simp [start hf,gapD,he,FourCycles.Confinement.delta,hx.1.fix]
  have hp' := eventually_nhdsWithin_sign_eq_of_deriv_pos (push h hf hn hx he hr) ho
  refine (show ∀ᶠ u in 𝓝[>] (0:ℝ),False from ?_).exists.choose_spec
  filter_upwards [hv.fst_nhds.eventually (Ioi_mem_nhds h.A),hm.eventually (hu.near h.oval.infinity hs),
    hv.eventually ha,hb.snd_nhds.eventually (Ioi_mem_nhds h.A),
    hp.eventually hw,hp.eventually ((hc L (left_mem_Icc.mpr hL.2.le)).eventually_mem (Iio_mem_nhds hh)),
    hp'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hA hfull he' hy hr' hlow hhigh ht'
  have hq : Bay (g u) := ⟨h.q,h.k,hA,h.gap⟩
  have hi : (g u).R (g u).A<0 := by
    rw [Ascend.height_eq hq.range]
    change (arc p u).2.2-Ascend.ceiling p (arc p u).1 (arc p u).2.1<0
    dsimp [arc]
    linarith only [sq_pos_of_pos (show 0<u from ht')]
  have hi' : 0<σ (g u) (b u) x := sign_eq_one_iff.mp (hhigh.trans (sign_pos (sub_pos.mpr ht')))
  simp only [Hopf.displacement,spec] at hlow hr'
  exact cannot_rise hq hfull (div_pos (neg_pos.mpr hi) (add_pos zero_lt_one hq.A)) he' hy hL.2 hr' hlow hi'

theorem normalized_clean (h : Bay p) (hu : Full (model p)) (hs : SimpleZeros (model p))
    (he : p.field.eval m=0) (hy : 0<m.2) (hd : 0<p.field.det m) : Tests.Clean p.field m := by
  intro G hg P x hr hn
  by_cases ht : p.field.trace m=0
  · let u : Two.Neutral p := ⟨m,G,P,x,hy,he,hg,hr,hn⟩
    have hv := focus_neutral h u ht hd
    obtain ⟨y,hx⟩ := u.touch
    change Two.Touch p m y at hx
    rw [(Ascend.vertex_eq h.ascend he hy ht).1] at hx
    exact forbid h hv hu hs hx
  exact (normalize_strict h hu he hy ht G hg P x hr).ne hn
end Chambers.Fence.Crowd
