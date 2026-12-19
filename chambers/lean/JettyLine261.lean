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
theorem half (h:Guard f K) (b:Plane→ℝ) (hb:Continuous b) (ho:0<b 0) (v:Plane) (hv:v.1≠0)
    (hline:∀ (x:Plane) (t:ℝ),b (x+t • v)=b x)
    (ht:∀ x,b x=0 → 0<wedge (vel f x) v):∀ x∈closure (Wheel.inner K),0<b x:=by
  have he:∀ x∈closure (Wheel.inner K),b x≠0:=by
    intro x hx hh
    let S:=closure (Wheel.inner K) ∩ {p | b p=0}
    have hk:IsCompact S:=h.compact_inner.inter_right (isClosed_eq hb continuous_const)
    let W:=fun p:Plane=>v.1*p.1
    have hW:Continuous W:=by unfold W;fun_prop
    obtain ⟨q,⟨hq,hs⟩,hmax⟩:=hk.exists_isMaxOn ⟨x,hx,hh⟩ hW.continuousOn
    let g:=fun t:ℝ=>q+t • v
    have he:g 0=q:=by simp [g]
    have hd:HasDerivAt g v 0:=by simpa [g] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
    have hlim:Tendsto g (𝓝[>] 0) (𝓝 q):=by
      simpa only [he] using hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    have h₁:∀ᶠ t in 𝓝[>] (0:ℝ),g t∈Wheel.inner K:=by
      rcases h.closure_cases hq with hq|hq
      · exact hlim.eventually ((inner_open h.finiteSize.isClosed).eventually_mem hq)
      exact h.curve_future hd (he.symm ▸ hq) (he.symm ▸ ht q hs)
    obtain ⟨t,ht,hh⟩:=(eventually_mem_nhdsWithin.and h₁).exists
    have hl: W (g t)≤W q:=hmax ⟨subset_closure hh,(hline q t).trans hs⟩
    simp [g,W] at hl
    linarith only [hl,mul_pos (show 0<t from ht) (sq_pos_of_ne_zero hv)]
  intro x hx
  by_contra! hn
  have hc:Continuous (fun t:ℝ=>b (t • x)):=by fun_prop
  have hi:0∈Icc (b ((1:ℝ) • x)) (b ((0:ℝ) • x)):=by simpa using And.intro hn ho.le
  obtain ⟨t,ht,h₀⟩:=intermediate_value_Icc' zero_le_one hc.continuousOn hi
  apply he (t • x) _ h₀
  rcases ht.2.eq_or_lt with rfl|hh
  · simpa using hx
  exact subset_closure ((h.closure_cases hx).elim (fun hv=>inner_scale hv ht) (fun hv=>rim_inner hv ⟨ht.1,hh⟩))
end Chambers.Jetty