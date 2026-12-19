import SkiesCoastFiber261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit.SaddleProduct.Weight
open Chambers.Return
variable {f:Coeff} {p:Space} {m:Plane} {G:Set Plane} {P:ℝ→ℝ} {u:ℝ} (w:Weight)
def Point (f:Coeff) (p:Space):=∃z T,ClosedOrbit f z T ∧ w.Quiet f z T ∧ z 0=p
theorem pointed_limit (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : w.Valid f) (hpw : ¬weak f p)
    (he : ∃ᶠ v : Coeff × Space in 𝓝 (f,p), w.Point v.1 v.2) :
    ∃ z T, ClosedOrbit f z T ∧ z 0=p := by
  obtain ⟨D,hD⟩ := w.expanding_bound h₁ h₂ h₃
  by_contra hn
  apply he
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨T,hT⟩ := hz.choice
  have hf : Tendsto Prod.fst (l:Filter (Coeff × Space)) (𝓝 f) := continuousAt_fst.tendsto.mono_left hl
  have hp : Tendsto Prod.snd (l:Filter (Coeff × Space)) (𝓝 p) := continuousAt_snd.tendsto.mono_left hl
  have hz := hT.mono fun _ h => h.1
  have hd : ∀ᶠ n in (l:Filter (Coeff × Space)), T n∈Icc 0 D := by
    filter_upwards [hT,hf.eventually hD] with n ht hb
    exact ⟨ht.1.pos.le,(hb _ _ ht.1 ht.2.1).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have h₀ : x 0=p := tendsto_nhds_unique (hx' 0) (hp.congr' (hT.mono fun _ h => h.2.2.symm))
  have hm := not_stationary_local (fun hv => simple_coordinates h₁ h₂ ⟨hx.mem 0,hv⟩ (by rwa [h₀])) hf hz (hd.mono fun _ h => h.2) hx hx'
  obtain ⟨P,hP⟩ := closed_of_limit hf hz hd hm hx'
  exact hn ⟨x,P,hP,h₀⟩


theorem point_of (hr:FourCycles.ReturnAt (field f) G P u) (ht:w.s*(deriv P u-1)≤0) (hm:m∈G):
    w.Point f (Lift.up m):=by
  obtain ⟨z,T,hz,he⟩:=Lift.of_periodic hr.1
  obtain ⟨t,h₀⟩:=he.symm.subset ⟨m,hm,rfl⟩
  let v:=fun s=>z (s+t)
  have hv:ClosedOrbit f v T:=hz.shift t
  have hq:range v=Lift.up '' G:=by
    rw [←he];ext u
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self _
    rintro ⟨s,rfl⟩;exact ⟨s-t,by simp [v]⟩
  refine ⟨v,T,hv,?_,by simpa [v] using h₀⟩
  rw [←Wheel.lift_eq hq] at hr
  rw [multiplier hv hr,growth] at ht
  rcases mul_nonpos_iff.mp ht with ⟨h,hh⟩|⟨h,hh⟩
  · exact mul_nonpos_of_nonneg_of_nonpos h (Real.exp_le_one_iff.mp (sub_nonpos.mp hh))
  exact mul_nonpos_of_nonpos_of_nonneg h (Real.one_le_exp_iff.mp (sub_nonneg.mp hh))
theorem shrinks (h₁:SimpleZeros f) (h₂:¬badInfinity f) (h₃:w.Valid f) (hw:∀p,weak f p→affine p=m)
    (hv:∀G,¬(field f).PeriodicOrbit G) {S:Set Plane} (ho:S∈𝓝 m):
    ∀ᶠ g in 𝓝 f,∀G P u,FourCycles.ReturnAt (field g) G P u→w.s*(deriv P u-1)≤0→G⊆S:=by
  have hh:∀ᶠ g in 𝓝 f,∀p∈disk,w.Point g p→affine p∈S:=by
    apply Chambers.disk_compact.eventually_forall_of_forall_eventually
    intro p _
    by_cases he:weak f p
    · have hq:ContinuousAt (fun a:Coeff×Space=>affine a.2) (f,p):=(Ridge.affine_cont he.2.1).comp (x:=(f,p)) (f:=fun a:Coeff×Space=>a.2) continuousAt_snd
      have hs:S∈𝓝 (affine p):=by rwa [hw _ he]
      exact (hq.eventually hs).mono (fun _ hx _=>hx)
    have hn:∀ᶠ q:Coeff×Space in 𝓝 (f,p),¬w.Point q.1 q.2:=by
      by_contra! hq
      obtain ⟨_,_,hz,_⟩:=w.pointed_limit h₁ h₂ h₃ he hq
      exact hv _ hz.projects
    exact hn.mono (fun _ hx hp=>(hx hp).elim)
  filter_upwards [hh] with g hg G P r hr ht q hq
  have ha:=w.point_of hr ht hq
  obtain ⟨z,T,hz,_,he⟩:=ha
  have hi:=hg _ (he ▸ hz.mem 0) (w.point_of hr ht hq)
  rwa [Lift.affine_up] at hi
end Chambers.Limit.SaddleProduct.Weight