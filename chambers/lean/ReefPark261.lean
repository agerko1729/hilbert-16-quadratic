import ReefInverse261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
theorem centerC:Continuous center:=by unfold center origin;fun_prop
theorem abundance (hz:z∈Domain i):∃ᶠ a in 𝓝 (center z),Strikes i a:=by
  obtain ⟨H⟩:=(Domain.home hz).flat.sectionFlow
  obtain ⟨s⟩:=solve (Domain.home hz) (Domain.away hz) H
  exact s.enter.frequently (((mem_closure_iff_frequently.mp (clos hz)).and_eventually (s.shoots hz)).mono fun _ h=>h.2 h.1)
theorem attach (hz:z∈Domain i):∃f,Label f i z ∧ ∀ᶠ a in 𝓝 (center z),Strikes i a → JoinedIn U f (G (read a)):=by
  obtain ⟨H⟩:=(Domain.home hz).flat.sectionFlow
  obtain ⟨s⟩:=solve (Domain.home hz) (Domain.away hz) H
  let F:=fun v=>G (read (s.view v))
  have hp:ContDiffAt ℝ 1 F (point z):=by
    have hv:ContDiffAt ℝ 1 (fun w=>read (s.view w)) (point z):=(readC _).contDiffAt.comp _ s.vel
    have he:read (s.view (point z))=axis z:=by rw [s.init];rfl
    have hu:ContDiffAt ℝ 1 G (read (s.view (point z))):=by rw [he];exact (Domain.home hz).reg.contDiffAt
    exact hu.comp (f:=fun w=>read (s.view w)) (point z) hv
  obtain ⟨r,hr,hh⟩:=Metric.mem_nhds_iff.mp ((hp.eventually (by simp)).and ((s.shoots hz).and (s.enter.eventually (live hz))))
  let K:=Metric.ball (point z) r ∩ Quarter i
  have hw:=Metric.ball_mem_nhds (point z) hr
  obtain ⟨v,hv,hv'⟩:=((mem_closure_iff_frequently.mp (clos hz)).and_eventually hw).exists
  have hk:v∈K:=⟨hv',hv⟩
  have hc:ContinuousOn F K:=fun _ h=>(hh h.1).1.continuousAt.continuousWithinAt
  have hd:=(((convex_ball _ _).inter (convex i)).isPathConnected ⟨v,hk⟩).image' hc
  have hU:F '' K⊆U:=by
    rintro _ ⟨u,hu,rfl⟩
    exact ((hh hu.1).2.2 ((hh hu.1).2.1 hu.2)).live
  have hf:∀ᶠ a in 𝓝 (center z),Strikes i a → JoinedIn U (F v) (G (read a)):=by
    apply eventually_nhdsWithin_iff.mp
    filter_upwards [s.catches hz,(back hz H).eventually hw] with a ha hb
    have hm:inverse H a∈K:=⟨hb,ha.1⟩
    rw [←ha.2]
    exact (hd.joinedIn _ (mem_image_of_mem F hk) _ (mem_image_of_mem F hm)).mono hU
  exact ⟨F v,mem_closure_iff_frequently.mpr (((abundance hz).and_eventually hf).mono fun _ h=>⟨h.1,h.2 h.1⟩),hf⟩
variable {f g:Coeff}
theorem Label.scope (hf:Label f i z) (hz:z∈Domain i):∀ᶠ a in 𝓝 (center z),Strikes i a → JoinedIn U f (G (read a)):=by
  obtain ⟨g,_,hg⟩:=attach hz
  obtain ⟨a,ha,hh⟩:=((mem_closure_iff_frequently.mp hf).and_eventually hg).exists
  exact hg.mono fun _ h hs=>(ha.2.trans (hh ha.1).symm).trans (h hs)
theorem Label.unique (hf:Label f i z) (hg:Label g i z) (hz:z∈Domain i):JoinedIn U f g:=by
  obtain ⟨a,ha,hh⟩:=((mem_closure_iff_frequently.mp hg).and_eventually (hf.scope hz)).exists
  exact (hh ha.1).trans ha.2.symm
end Lens
end Chambers.Rock.Reef