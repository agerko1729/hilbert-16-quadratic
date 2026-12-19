import WashBoth261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}

abbrev ball:=Metric.sphere (0:Plane) 1
theorem unit (h:p∈ball):‖p‖=1:=by simpa [ball,Metric.mem_sphere] using h
theorem nn (h:p∈ball):p≠0:=by rintro rfl;simpa using unit h
def ray (p:Plane):=‖p‖⁻¹ • p
theorem on_sphere (hn:p≠0):ray p∈ball:=by
  rw [ball,Metric.mem_sphere,dist_zero_right,ray,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
theorem recovered (hn:p≠0):‖p‖ • ray p=p:=smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) p
def cone (f:Coeff) (K:Set Plane):=closure {z:Plane×Plane|z.1∈rim K ∧ vel f z.1≠0 ∧ z.2=ray (vel f z.1)}
lemma actual (hp:p∈rim K) (hn:vel f p≠0):(p,ray (vel f p))∈cone f K:=subset_closure ⟨hp,hn,rfl⟩
lemma compact_cone (h:Guard f K):IsCompact (cone f K):=by
  have hs:IsCompact (rim K ×ˢ ball):=h.compact_rim.prod (isCompact_sphere _ _)
  apply hs.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hs.isClosed
  rintro ⟨p,q⟩ ⟨hp,hn,hq⟩;change q=ray (vel f p) at hq;subst q;exact ⟨hp,on_sphere hn⟩
lemma geometry (h:Guard f K) (hp:(p,q)∈cone f K):p∈rim K ∧ q∈ball ∧ vel f p=‖vel f p‖ • q ∧ 0≤wedge p q:=by
  let S:Plane×Plane→Plane:=fun z=>vel f z.1
  have hc:Continuous S:=by unfold S vel hom;fun_prop
  have hh:Continuous (fun z:Plane×Plane=>wedge z.1 z.2):=by unfold wedge;fun_prop
  have he:=((h.compact_rim.isClosed.prod (isCompact_sphere (0:Plane) 1).isClosed).inter
    (isClosed_eq hc (hc.norm.smul continuous_snd))).inter (isClosed_le (continuous_const (y:= (0:ℝ))) hh)
  obtain ⟨⟨⟨ha,hb⟩,he⟩,hd⟩:=closure_minimal (s:={z:Plane×Plane|z.1∈rim K ∧ vel f z.1≠0 ∧ z.2=ray (vel f z.1)}) (by
    rintro ⟨u,v⟩ ⟨hp,hn,hq⟩;change v=ray (vel f u) at hq;subst v
    refine ⟨⟨⟨hp,on_sphere hn⟩,(recovered hn).symm⟩,?_⟩
    change 0≤wedge u (ray _)
    rw [ray,wedge_scale₂];exact mul_nonneg (by positivity) (h.nonneg hp)) he hp
  exact ⟨ha,hb,he,hd⟩
lemma spin_D (f:Coeff):ContDiff ℝ 1 (Wheel.spin f):=by unfold Wheel.spin wedge vel hom;fun_prop
lemma vel_D (f:Coeff):ContDiff ℝ 1 (vel f):=by unfold vel hom;fun_prop
variable (L:Plane→L[ℝ]ℝ)
def value (f:Coeff) (L:Plane→L[ℝ]ℝ) (x:ℝ) (p:Plane):=Wheel.spin f p-x*L (vel f p)
def pressure (f:Coeff) (L:Plane→L[ℝ]ℝ) (x:ℝ) (p:Plane×Plane):=
  fderiv ℝ (Wheel.spin f) p.1 p.2-x*L (fderiv ℝ (vel f) p.1 p.2)
lemma small (h:Guard f K):∀ᶠ x:ℝ in 𝓝 0,∀z∈cone f K,0<wedge z.1 z.2-x*L z.2 ∨ pressure f L x z≠0:=by
  have hc:Continuous (fun u:ℝ×(Plane×Plane)=>wedge u.2.1 u.2.2-u.1*L u.2.2):=by unfold wedge;fun_prop
  have hh:Continuous (fun u:ℝ×(Plane×Plane)=>pressure f L u.1 u.2):=by
    have hs:Continuous (fderiv ℝ (Wheel.spin f)):= (spin_D f).continuous_fderiv one_ne_zero
    have hv:Continuous (fderiv ℝ (vel f)):= (vel_D f).continuous_fderiv one_ne_zero
    unfold pressure;fun_prop
  apply (compact_cone h).eventually_forall_of_forall_eventually
  rintro ⟨p,q⟩ hp
  obtain ⟨ha,hq,he,hs⟩:=geometry h hp
  rcases hs.eq_or_lt with hn|hn
  swap
  · have ht:0<wedge p q-0*L q:=by simpa using hn
    exact ((hc.tendsto (0,p,q)).eventually_const_lt ht).mono fun _ h=>.inl h
  have hw:Wheel.spin f p=0:=by unfold Wheel.spin;rw [he,wedge_scale₂,←hn,mul_zero]
  obtain ⟨s,rfl⟩:=Equator.proportional (h.nonzero ha.1) hn.symm
  have hs:s≠0:=by intro he';exact nn hq (by simp [he'])
  have ht:pressure f L 0 (p,s • p)≠0:=by
    unfold pressure;rw [zero_mul,sub_zero,h.toRotor.spin_turn p s hw]
    exact neg_ne_zero.mpr (mul_ne_zero hs (h.rot _ (h.nonzero ha.1)).ne')
  exact ((hh.continuousAt (x:=(0,p,s • p))).eventually_ne ht).mono fun _ h=>.inr h
end Chambers.Portico
