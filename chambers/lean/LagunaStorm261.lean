import LagunaWind261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Isle
open Wheel Cut
variable {f g:Coeff}{u p:Plane}{P:Base}{K H:Set Plane}
section
open Limit Lift
variable {z:ℝ→Space}
theorem one_to_one (he:Separate f K) (hz:Trajectory f z) (hr:∀ t,affine (z t)∈rim K):Injective z:=by
  have hn {a b : ℝ} (h₁ : a < b) (h₂ : z b = z a) : False := by
    obtain ⟨T,hT⟩ := hz.first_period (sub_pos.mpr h₁) (by simpa using hz.period_of_hit h₂ 0)
    exact Set.disjoint_left.mp (he _ hT.projects) (hr 0).1 (mem_range_self 0)
  intro a b he
  rcases lt_trichotomy a b with hv|hv|hv
  · exact (hn hv he.symm).elim
  · exact hv
  · exact (hn hv he).elim
theorem ends {l:Filter ℝ} [NeBot l] (h:Guard f K) (he:∀ x∈rim K,vel f x=0 → x=u)
    (hz:EdgeMotion f K z) (ht:∃ p∈Limit.fixed f,Tendsto z l (𝓝 p)):
    Tendsto (affine ∘ z) l (𝓝 u):=by
  obtain ⟨p,hp,ht⟩:=ht
  obtain ⟨q,hq,rfl⟩:p∈up '' rim K:=(h.compact_rim.image continuous_up).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun t=>⟨_,hz.2.2 t,up_affine (hz.1.mem t) (hz.1.height_pos hz.2.1 t)⟩)
  have hv:= (finite_zero (up_pos q).ne' hp.2).2
  rw [affine_up] at hv
  have hu:=(chart_cont (up_pos q)).tendsto.comp ht
  rwa [affine_up,he q hq hv] at hu

end
theorem disjoint_rim (h:Sectorial P) (hk:Guard P.W K) (hs:Separate P.W K)
    (hg:Guard g H) (he:Enters P.W g H) (hp:RadialPull P.W H) (hr:p∈rim K):p∉Wheel.inner H:=by
  intro hi
  have hu:vel P.W p≠0:=fun hv=>hk.nonzero hr.1 (hp.sole (subset_closure hi) hv)
  obtain ⟨z,hz,hw,hp',hk'⟩:=hk.rim_through hr hu
  have ht:=ends hk (h.knot K hk) ⟨hz,hw,hk'⟩
    (hk.end_top hz.solution (hz.height_pos hw) (one_to_one hs hz hk') hk')
  have ha:(1,0)∈closure (Wheel.inner H):=by
    apply isClosed_closure.mem_of_tendsto ht
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact subset_closure (hg.run_enter hk.toRotor hz he hw (hp'.symm ▸ hi) ht)
  have hd:=hp.sole ha (show vel P.W (1,0)=0 from (SecWeak.other ..).1)
  simpa using congrArg Prod.fst hd
theorem subset_inner (h:Sectorial P) (hk:Guard P.W K) (hs:Separate P.W K)
    (hg:Guard g H) (he:Enters P.W g H) (hp:RadialPull P.W H):Wheel.inner H⊆Wheel.inner K:=by
  intro p hi
  rcases eq_or_ne p 0 with rfl|hn
  · exact hk.origin
  obtain ⟨r,hr,hv⟩:=hk.point hn
  have ht:1<r:=by
    by_contra! ht
    apply disjoint_rim h hk hs hg he hp hv
    intro s hs;rw [smul_smul];exact hi _ ⟨mul_nonneg hs.1 hr.le,(mul_le_of_le_one_left hr.le hs.2).trans ht⟩
  simpa only [inv_smul_smul₀ hr.ne'] using rim_inner hv ⟨(inv_pos.mpr hr).le,inv_lt_one_of_one_lt₀ ht⟩
def clouds : Set (Base×Plane):={z|Sectorial z.1 ∧ ∃K,Guard z.1.W K ∧ Separate z.1.W K ∧ z.2∈rim K}
def storm (P:Base):Set Plane:=(fun p=>(P,p)) ⁻¹' closure clouds
theorem storm_sub:storm P⊆sky P:=fun _ hp=>closure_mono (show clouds⊆loops from
  fun _ ⟨ha,k,hk,_,hq⟩=>⟨ha,k,hk,hq⟩) hp
theorem storm_compact (h:0<leadResultant P.W):IsCompact (storm P):=
  (sky_compact h).of_isClosed_subset (isClosed_closure.preimage (continuous_const.prodMk continuous_id)) storm_sub
theorem storm_clear (h:Inlet.Laguna.Wind P):0∉storm P:=by
  obtain ⟨g,H,_,_,hg,he,hp,_⟩:=h
  intro hh
  have hv:∃ᶠ z in 𝓝 ((P,0):Base×Plane),z∈clouds:=mem_closure_iff_frequently.mp hh
  have ha:Tendsto (fun z:Base×Plane=>z.1.W) (𝓝 (P,0)) (𝓝 P.W):=(Base.contW.comp continuous_fst).tendsto _
  have hb:∀ᶠ z in 𝓝 ((P,0):Base×Plane),z.2∈Wheel.inner H:=continuousAt_snd.eventually_mem ((inner_open hg.finiteSize.isClosed).mem_nhds hg.origin)
  obtain ⟨z,⟨ha,_,hk,hs,hr⟩,⟨he,hp⟩,hi⟩:=(hv.and_eventually ((ha.eventually ((he.near hg).and (hp.near hg (SecWeak.rotor ..)))).and hb)).exists
  exact disjoint_rim ha hk hs hg he (hp hk.base) hr hi
end Chambers.Sct.Hold.Isle