import SkiesEchoDifferentials261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel
variable {p C R:ℝ} {x y:Box}
def J (x:Box) (z:ℝ):=z^3/(c x+z)
def J' (x:Box) (z:ℝ):=z^2*(3*c x+2*z)/(c x+z)^2
def bright (p:ℝ) (x:Box) (z:ℝ):=c x*(τ p*c x-3)+(k p*c x-2)*z
def heat (p:ℝ) (x:Box) (z u:ℝ):=r p*β p x*z^2*((b x-z)*(k p*c x-2)*z^2+bright p x z*u^2/(c x+z)^2)
def Wt (p:ℝ) (x:Box) (z u:ℝ):=k p*z*change p x z-r p*z*dt p x*u
def φ (p:ℝ) (x:Box) (z:ℝ):=z*M p x z/G x z
def φ' (p:ℝ) (x:Box) (z:ℝ):=(M p x z+z*M' p x z-φ p x z*G' x z)/G x z
def χ (p:ℝ) (x:Box) (z:ℝ):=τ p*ν p x-p*φ p x z
def ψ (p:ℝ) (x:Box) (e z u:ℝ):= -r p*δ p x*z^2+e*z-r p*β p x*J x z-d p x z*φ p x z+χ p x z*u
def ψ' (p:ℝ) (x:Box) (e z u:ℝ):= -2*r p*δ p x*z+e-r p*β p x*J' x z-dz p x z*φ p x z-(d p x z+p*u)*φ' p x z
def press (p:ℝ) (x:Box) (e z u:ℝ):=heat p x z u+e*((1+k p*z)*u^2-z*f p x z)
variable {z:ℝ}
theorem coeff₀ (hG:G x z≠0):φ p x z*G x z=z*M p x z:=div_mul_cancel₀ _ hG
theorem coeff₁ (hG:G x z≠0):φ' p x z*G x z+φ p x z*G' x z=M p x z+z*M' p x z:=by
  rw [φ',div_mul_cancel₀ _ hG,sub_add_cancel]
def work (p:ℝ) (x:Box) (e z u:ℝ):=
  (ψ p x e z u+(χ p x z-(1+z)*φ' p x z)*u)*W p x z u-
    u*(Wt p x z u+(1+z)*u*ψ' p x e z u+(1+z)*φ p x z*Wz p x z u+ψ p x e z u*Wu p x z u)

theorem corrected (p:ℝ) (x:Box) (z:ℝ) (hz:c x+z≠0):
    k p*z*G x z*J x z=k p*z^4*(a x-z)*(b x-z):=by
  unfold G J;field_simp
theorem slope (p:ℝ) (x:Box) (z:ℝ) (hz:c x+z≠0):
    p*J x z+(1+z)*J' x z-τ p*z^2= -z^2*bright p x z/(c x+z)^2:=by
  unfold J J' bright τ k;field_simp;ring
set_option maxHeartbeats 1000000 in
theorem identity (h:Force p x) (hG:G x z≠0) (e u:ℝ):work p x e z u= -press p x e z u:=by
  have hz:c x+z≠0:=right_ne_zero_of_mul hG
  have h₀:=coeff₀ (p:=p) hG
  have h₁:=coeff₁ (p:=p) hG
  have hm:=match₀ p x z
  have he:=total p x
  have hf:=corrected p x z hz
  have hd:=slope p x z hz
  unfold work press heat W Wz Wt Wu ψ ψ' χ f d fz dz dt
  rw [change_eq]
  simp only [τ,k,r,T] at *
  linear_combination (p+1)*((2*p+3)*z^2*(z+t p x)-(1+z)*u-2*p*z*u)*h₀ -
    (p+1)*u*z*(1+z)*h₁+(2*p+3)*z^3*hm + (p+2)*(2*p+3)*z^2*u^2*he +
    (2*p+3)*β p x*(u^2*hd-hf)
theorem brilliance (h:Force p x) (hz: -1≤z):0<bright p x z:=by
  have hv:2<τ p*c x:=by unfold τ;linarith only [h.kc,h.cp]
  have he:=mul_pos (sub_pos.mpr hv) (sub_pos.mpr h.side)
  have hh:=mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr h.kc.le)
  unfold bright τ at *
  linarith only [he,hh]
theorem warm (h:Force p x) (hz:z<b x) (he:0<bright p x z) (u:ℝ):0≤heat p x z u∧(z≠0→0<heat p x z u):=by
  have hp:=mul_pos h.rp h.bp
  have ht:=mul_pos (sub_pos.mpr hz) (sub_pos.mpr h.kc)
  have hu:0≤bright p x z*u^2/(c x+z)^2:=by positivity
  unfold heat
  exact ⟨by positivity,fun h=>by positivity⟩
theorem boost (h:Force p x) (q:Plane) (hq: -1≤q.1 ∧ q.1<b x ∧ q≠0):
    ∀ᶠ v:ℝ×Plane in 𝓝 (0,q),0<v.1→0<press p x v.1 v.2.1 v.2.2:=by
  have hu:=brilliance h hq.1
  by_cases hz:q.1=0
  · have hh:q.2≠0:=fun he=>hq.2.2 (Prod.ext hz he)
    let g:=fun v:ℝ×Plane=>(1+k p*v.2.1)*v.2.2^2-v.2.1*f p x v.2.1
    have hg:Continuous g:=by unfold g f G;fun_prop
    have hp:0<g (0,q):=by simpa [g,hz] using sq_pos_of_ne_zero hh
    have hb:Continuous (fun v:ℝ×Plane=>bright p x v.2.1):=by unfold bright;fun_prop
    filter_upwards [(hg.tendsto (0,q)).eventually_const_lt hp,(hb.tendsto (0,q)).eventually_const_lt hu,
      (continuous_snd.fst.tendsto ((0:ℝ),q)).eventually_lt_const hq.2.1] with v hv he hy ht
    exact add_pos_of_nonneg_of_pos (warm h hy he _).1 (mul_pos ht hv)
  have hp:0<press p x 0 q.1 q.2:=by
    unfold press;rw [zero_mul,add_zero]
    exact (warm h hq.2.1 hu _).2 hz
  have hh:0<c x+q.1:=by linarith only [hq.1,h.side]
  have hc:ContinuousAt (fun v:ℝ×Plane=>press p x v.1 v.2.1 v.2.2) (0,q):=by
    unfold press heat bright f G;fun_prop (disch:=positivity)
  exact (hc.eventually_const_lt hp).mono (fun _ he _=>he)
end Chambers.Skies.Median.Coast.Wave.Echo