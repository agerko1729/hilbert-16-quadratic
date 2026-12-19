import PorticoCone261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable (L:Plane→L[ℝ]ℝ)
theorem tangent (h:Guard f K):∀ᶠx:ℝ in 𝓝 0,∀p∈rim K,0≤value f L x p:=by
  filter_upwards [small L h] with x hx
  intro p hp
  have hc:Continuous (value f L x):=by unfold value Wheel.spin vel hom wedge;fun_prop
  obtain ⟨z,hz,hm⟩:=h.compact_rim.exists_isMinOn ⟨p,hp⟩ hc.continuousOn
  refine le_trans ?_ (hm hp)
  by_cases hn:vel f z=0
  · simp [value,Wheel.spin,hn,wedge]
  let v:=ray (vel f z)
  have he:‖vel f z‖ • v=vel f z:=recovered hn
  rcases hx (z,v) (actual hz hn) with hj|hj
  · rw [value,Wheel.spin,←he,wedge_scale₂,map_smul,smul_eq_mul]
    nlinarith only [mul_nonneg (norm_nonneg (vel f z)) hj.le]
  obtain ⟨u,hu,hw,hu',hi⟩:=h.rim_through hz hn
  let a:=affine ∘ u
  have ha:a 0=z:=hu'
  have hd:HasDerivAt a (((u 0).2*‖vel f z‖) • v) 0:=by
    rw [mul_smul,he,←hu'];exact hu.affine_rate hw.ne'
  have ht:IsLocalMin (value f L x ∘ a) 0:=by
    unfold IsLocalMin IsMinFilter;exact Eventually.of_forall fun t=>by rw [comp_apply,ha];exact hm (hi t)
  have hW:=((spin_D f).differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd ha.symm
  have hV:=((vel_D f).differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd ha.symm
  have hD:HasDerivAt (value f L x ∘ a) (((u 0).2*‖vel f z‖)*pressure f L x (z,v)) 0:=by
    apply (hW.fun_sub ((L.hasFDerivAt.comp_hasDerivAt 0 hV).const_mul x)).congr_deriv
    simp only [pressure,map_smul,smul_eq_mul];ring
  exact (mul_ne_zero (mul_ne_zero hw.ne' (norm_ne_zero_iff.mpr hn)) hj (ht.hasDerivAt_eq_zero hD)).elim
theorem cone_pos (h:Guard f K) (hp:(p,q)∈cone f K):0<wedge p q:=by
  let L:Plane→L[ℝ]ℝ:=q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hl:0<L q:=by
    have hz:=sq_pos (nn (geometry h hp).2.1)
    simp [L,Affine.sq] at *;nlinarith only [hz]
  obtain ⟨x,hx,he⟩:=((tangent L h).filter_mono nhdsWithin_le_nhds |>.and
    (eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  have hc:Continuous (fun p:Plane×Plane=>wedge p.1 p.2-x*L p.2):=by unfold wedge;fun_prop
  have ht:cone f K⊆{p|0≤wedge p.1 p.2-x*L p.2}:=by
    apply closure_minimal _ (isClosed_le continuous_const hc)
    rintro ⟨p,q⟩ ⟨hp,hn,hq⟩
    change q=ray (vel f p) at hq
    change 0≤wedge p q-x*L q
    rw [hq,ray,wedge_scale₂,map_smul,smul_eq_mul]
    have hk:=mul_nonneg (inv_nonneg.mpr (norm_nonneg (vel f p))) (hx p hp)
    unfold value Wheel.spin at hk
    linarith only [hk]
  exact (mul_pos he hl).trans_le (sub_nonneg.mp (ht hp))
end Chambers.Portico
