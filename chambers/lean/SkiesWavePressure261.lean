import SkiesWaveDifferentials261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
def f (p:ℝ) (x:Box) (z:ℝ):=k p*z*G x z
def fz (p:ℝ) (x:Box) (z:ℝ):=k p*(G x z+z*G' x z)
def d (p:ℝ) (x:Box) (z:ℝ):= -r p*z*(z+t p x)
def dz (p:ℝ) (x:Box) (z:ℝ):= -r p*(2*z+t p x)
def W (p:ℝ) (x:Box) (z u:ℝ):=f p x z+d p x z*u+p*u^2
def Wz (p:ℝ) (x:Box) (z u:ℝ):=fz p x z+dz p x z*u
def Wu (p:ℝ) (x:Box) (z u:ℝ):=d p x z+2*p*u
def Wt (p:ℝ) (x:Box) (z u:ℝ):=k p*z*change p x z-r p*z*dt p x*u
def φ (p:ℝ) (x:Box) (z:ℝ):=z*M p x z/G x z
def φ' (p:ℝ) (x:Box) (z:ℝ):=(M p x z+z*M' p x z-φ p x z*G' x z)/G x z
def χ (p:ℝ) (x:Box) (z:ℝ):=τ p-p*φ p x z
def ψ (p:ℝ) (x:Box) (e z u:ℝ):= -r p*z^2-e*z-d p x z*φ p x z+χ p x z*u
def ψ' (p:ℝ) (x:Box) (e z u:ℝ):= -2*r p*z-e-dz p x z*φ p x z-(d p x z+p*u)*φ' p x z
def press (p:ℝ) (x:Box) (e z u:ℝ):=k p*r p*K p x*z^4+e*((1+k p*z)*u^2-z*f p x z)
variable {p z:ℝ} {x:Box}
theorem coeff₀ (hG:G x z≠0):φ p x z*G x z=z*M p x z:=div_mul_cancel₀ _ hG
theorem coeff₁ (hG:G x z≠0):φ' p x z*G x z+φ p x z*G' x z=M p x z+z*M' p x z:=by
  rw [φ',div_mul_cancel₀ _ hG,sub_add_cancel]
def work (p:ℝ) (x:Box) (e z u:ℝ):=
  (ψ p x e z u+(χ p x z-(1+z)*φ' p x z)*u)*W p x z u-
    u*(Wt p x z u+(1+z)*u*ψ' p x e z u+(1+z)*φ p x z*Wz p x z u+ψ p x e z u*Wu p x z u)
theorem identity (h:Range p x) (hG:G x z≠0) (e u:ℝ):work p x e z u=press p x e z u:=by
  have h₀:=coeff₀ (p:=p) hG
  have h₁:=coeff₁ (p:=p) hG
  have hm:=h.match₀ z
  unfold work press W Wz Wt Wu ψ ψ' χ f d fz dz dt
  rw [change_eq]
  simp only [τ,k,r] at *
  linear_combination (p+1)*((2*p+3)*z^2*(z+t p x)-(1+z)*u-2*p*z*u)*h₀ -
    (p+1)*u*z*(1+z)*h₁+(p+1)*(2*p+3)*z^3*hm
theorem boost (h:Range p x) (q:Plane) (hq:q≠0):
    ∀ᶠ v:ℝ×Plane in 𝓝 (0,q),0<v.1→0<press p x v.1 v.2.1 v.2.2:=by
  by_cases hz:q.1=0
  · have hu:q.2≠0:=fun he=>hq (Prod.ext hz he)
    let g:=fun v:ℝ×Plane=>(1+k p*v.2.1)*v.2.2^2-v.2.1*f p x v.2.1
    have hg:Continuous g:=by unfold g f G;fun_prop
    have hp:0<g (0,q):=by simpa [g,hz] using sq_pos_of_ne_zero hu
    filter_upwards [(hg.tendsto (0,q)).eventually_const_lt hp] with v hv ht
    change 0<k p*r p*K p x*v.2.1^4+v.1*g v
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos (mul_pos h.kp h.rp) h.pos).le (by positivity)) (mul_pos ht hv)
  have hp:0<press p x 0 q.1 q.2:=by
    unfold press;rw [zero_mul,add_zero]
    exact mul_pos (mul_pos (mul_pos h.kp h.rp) h.pos) (by positivity)
  have hc:Continuous (fun v:ℝ×Plane=>press p x v.1 v.2.1 v.2.2):=by unfold press f G;fun_prop
  exact ((hc.tendsto (0,q)).eventually_const_lt hp).mono (fun _ he _=>he)
end Chambers.Skies.Median.Coast.Wave