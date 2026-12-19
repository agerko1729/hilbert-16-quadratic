import SkiesCoastHead261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit.SaddleProduct
variable {f:Coeff} {p:Space} {m:Plane}
theorem shrinks_at (h₁:SimpleZeros f) (h₂:¬badInfinity f) (hc:Common f) (hp:p∈fixed f)
    (hi:∀N:Network f,p∉N.knots) {W:Set Space} (hW:W∈𝓝 p):
    ∀ᶠu:Coeff×Space in 𝓝 (f,p),∀z T,ClosedOrbit u.1 z T→z 0=u.2→weak f p∧range z⊆W:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hh
  change ¬∀ᶠu:Coeff×Space in (l:Filter (Coeff×Space)),∀z T,ClosedOrbit u.1 z T→z 0=u.2→weak f p∧range z⊆W at hh
  have hb:=Ultrafilter.eventually_not.mpr hh
  push Not at hb
  obtain ⟨z,hz⟩:=hb.choice
  obtain ⟨T,hT⟩:=hz.choice
  have hf:Tendsto Prod.fst (l:Filter (Coeff×Space)) (𝓝 f):=continuousAt_fst.tendsto.mono_left hl
  have hy:Tendsto Prod.snd (l:Filter (Coeff×Space)) (𝓝 p):=continuousAt_snd.tendsto.mono_left hl
  have hz:=hT.mono (fun _ h=>h.1)
  obtain ⟨x,hx,hx'⟩:=Solution.extract (hz.mono fun _ h=>h.toTrajectory.solution) hf
  have he:x 0=p:=tendsto_nhds_unique (hx' 0) (hy.congr' (hT.mono fun _ h=>h.2.1.symm))
  have h₀:compact f (x 0)=0:=he.symm ▸ hp.2
  have hd:x=fun _=>p:=(hx.const_of_zero h₀).trans (by rw [he])
  by_cases ht:Tendsto T l atTop
  · have hX:limitOrbit l Prod.fst T x:=⟨z,hz,hx'⟩
    obtain ⟨N,hN⟩:=terminal hX h₁ h₂ hc hf ht hp (by rw [hd];exact tendsto_const_nhds)
    exact hi N hN
  rw [tendsto_atTop] at ht
  obtain ⟨D,hD⟩:=not_forall.mp ht
  have hu:∀ᶠn in (l:Filter (Coeff×Space)),T n≤D:=(Ultrafilter.eventually_not.mpr hD).mono (fun _ h=>(lt_of_not_ge h).le)
  have hw:weak f p:=by
    by_contra hn
    exact (not_stationary_local (fun hv=>simple_coordinates h₁ h₂ ⟨hx.mem 0,hv⟩ (by rwa [he])) hf hz hu hx hx').moving 0 h₀
  obtain ⟨n,h₃,h₄⟩:=(hT.and (inside hf hz hu hx' (fun v=>show W∈𝓝 (x v) by rwa [hd]))).exists
  exact h₃.2.2 hw h₄

open Lift
theorem shrinks_here (h₁:SimpleZeros f) (h₂:¬badInfinity f) (hc:Common f) (hp:vel f m=0)
    (hi:∀N:Network f,up m∉N.knots) {W:Set Plane} (hW:W∈𝓝 m):
    ∀ᶠu:Coeff×Plane in 𝓝 (f,m),∀G,(field u.1).PeriodicOrbit G→u.2∈G→0<det f m∧G⊆W:=by
  have hz:up m∈fixed f:=by
    refine ⟨up_disk _,?_⟩
    have hv:hom f (up m).1 (up m).2=0:=by rw [hom_affine (Wheel.up_pos m).ne',affine_up,hp,smul_zero]
    simp [compact,radial,hv,Prod.ext_iff]
  have hw:affine ⁻¹' W∈𝓝 (up m):=(Ridge.affine_cont (Wheel.up_pos m)).eventually (by rwa [affine_up])
  have hu:Continuous (fun u:Coeff×Plane=>(u.1,up u.2)):=continuous_fst.prodMk (continuous_up.comp continuous_snd)
  filter_upwards [(hu.tendsto (f,m)).eventually (shrinks_at h₁ h₂ hc hz hi hw)] with u hh G hG hq
  obtain ⟨z,T,hz,he⟩:=of_periodic hG
  obtain ⟨t,h₀⟩:=he.symm.subset ⟨u.2,hq,rfl⟩
  obtain ⟨hv,h₁⟩:=hh _ _ (hz.shift t) (by simpa using h₀)
  refine ⟨by simpa only [affine_up] using hv.2.2.1,?_⟩
  intro q hq
  obtain ⟨v,hv⟩:=he.symm.subset ⟨q,hq,rfl⟩
  simpa only [mem_preimage,sub_add_cancel,hv,affine_up] using h₁ (mem_range_self (v-t))
end Chambers.Limit.SaddleProduct