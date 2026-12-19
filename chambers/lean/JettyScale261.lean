import JettyPush261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
open Ascend.Basin (Area Patch code form)
open Ascend.Basin.Turn (central)
variable {p:Params} {r:ℝ}
def alpha (p:Params) (m:Plane) (d:ℝ):=p.A-(1+2*p.q)*d*m.2
def beta (p:Params) (d:ℝ):=1-p.A+(1-2*p.q)*d
def factor (p:Params) (m:Plane) (d:ℝ):=
  2/(beta p d+Real.sqrt ((beta p d)^2+4*alpha p m d))
structure Measure (p:Params) (m:Plane) (d r:ℝ):Prop where
  pos:0<r
  eqn:1-r^2*alpha p m d=r*beta p d

theorem scale_ok (h:0<alpha p m d):Measure p m d (factor p m d):=by
  let B:=beta p d
  let A:=alpha p m d
  let C:=Real.sqrt (B^2+4*A)
  have ha:0<A:=h
  have hc:C^2=B^2+4*A:=Real.sq_sqrt (by positivity)
  have hC:0≤C:=Real.sqrt_nonneg _
  have hb:0<B+C:=by
    by_contra! hn
    nlinarith only [hc,ha,sq_nonneg (B+C),mul_nonpos_of_nonneg_of_nonpos hC hn]
  change Measure p m d (2/(B+C))
  refine ⟨by positivity,?_⟩
  change 1-(2/(B+C))^2*A=2/(B+C)*B
  field_simp;linear_combination hc
theorem base (ha:0<p.A):factor p m 0=1:=by
  simp only [factor,alpha,beta,mul_zero,zero_mul,sub_zero,add_zero]
  rw [show (1-p.A)^2+4*p.A=(1+p.A)^2 by ring,Real.sqrt_sq (by linarith)]
  ring_nf
theorem approx (ha:0<p.A):Tendsto (factor p m) (𝓝 0) (𝓝 1) ∧
    ∀ᶠ d in 𝓝 0,Measure p m d (factor p m d):=by
  have hz:0<alpha p m 0:=by simpa [alpha] using ha
  have hc:Continuous (alpha p m):=by unfold alpha;fun_prop
  have hh:beta p 0+Real.sqrt ((beta p 0)^2+4*alpha p m 0)≠0:=by
    intro he
    have hh:=base (m:=m) ha
    rw [factor,he,div_zero] at hh;exact zero_ne_one hh
  have hv:ContinuousAt (factor p m) 0:=by
    unfold factor alpha beta at *;fun_prop (disch:=assumption)
  exact ⟨base ha ▸ hv.tendsto,((hc.tendsto 0).eventually (Ioi_mem_nhds hz)).mono fun _ h=>scale_ok h⟩
end Chambers.Jetty