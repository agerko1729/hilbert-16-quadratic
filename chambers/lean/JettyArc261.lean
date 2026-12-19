import JettyQuiet261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open Wheel Lift
open Chambers.Affine (wedge)
open Ascend.Basin (Area)
open Ascend.Basin.Turn (central centered)
open FourCycles (Params)
variable {p:Params} {K:Set Plane} {f:Coeff} {m u:Plane}
open Function Limit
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
    (hz:EdgeMotion f K z) (ht:∃ p∈fixed f,Tendsto z l (𝓝 p)):
    Tendsto (affine ∘ z) l (𝓝 u):=by
  obtain ⟨p,hp,ht⟩:=ht
  obtain ⟨q,hq,rfl⟩:p∈up '' rim K:=(h.compact_rim.image continuous_up).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun t=>⟨_,hz.2.2 t,up_affine (hz.1.mem t) (hz.1.height_pos hz.2.1 t)⟩)
  have hv:= (finite_zero (up_pos q).ne' hp.2).2
  rw [affine_up] at hv
  have hu:=(chart_cont (up_pos q)).tendsto.comp ht
  rwa [affine_up,he q hq hv] at hu
theorem connect (h:Guard f K) (hs:Separate f K) (he:∀ x∈rim K,vel f x=0 → x=u):
    ∃ w,(field f).Solution w ∧ (∃ s t,w s≠w t) ∧ Tendsto w atBot (𝓝 u) ∧ Tendsto w atTop (𝓝 u):=by
  obtain ⟨z,hz,hw,hr⟩:=h.has_motion
  have hv:=one_to_one hs hz hr
  have hw':=hz.height_pos hw
  have hs:=h.end_bot ⟨hz.mem,hz.ode⟩ hw' hv hr
  have ht:=h.end_top ⟨hz.mem,hz.ode⟩ hw' hv hr
  let k:=drift hz hw h.compact_rim hr
  let w:=(affine ∘ z) ∘ k.iso.symm
  have ode:(field f).Solution w:=by
    intro t
    rw [field_eval]
    have hu:=(hw' (k.iso.symm t)).ne'
    have hh:=(hz.affine_rate hu).scomp t (k.backwards t)
    rw [smul_smul,inv_mul_cancel₀ hu,one_smul] at hh
    exact hh
  refine ⟨w,ode,?_,(ends h he ⟨hz,hw,hr⟩ hs).comp k.iso.symm.tendsto_atBot,
    (ends h he ⟨hz,hw,hr⟩ ht).comp k.iso.symm.tendsto_atTop⟩
  exact ⟨0,1,((affine_inj hz.mem hw' hv).comp k.iso.symm.injective).ne zero_ne_one⟩
end Chambers.Jetty