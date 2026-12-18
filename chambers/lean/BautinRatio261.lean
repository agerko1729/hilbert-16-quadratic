import BautinTravel261
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Homogeneous quotients for the two ends of a rising flight.
The common positive factor diverges at both ends. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
open FourCycles.Saddle (S W F K height)
variable {p : Params}

def D (p : Params) (a b : ℝ) := a^2/p.k-(1-p.A)*a*b/p.q+p.A*b^2/(1+p.q)
def weight (p : Params) (a b : ℝ) :=
  -(p.C*a^4+p.e*a^3*b+(p.j-g p)*a^2*b^2+(p.A-1)*g p*a*b^3+p.q*(g p)^2*b^4)/
    ((a-p.A*b)*(a+b))

theorem Upper.denom (h : Upper p) {y b : ℝ} (hy : 0<y) (hb : 0<b) :
    -FourCycles.Saddle.F p y=S p y/(y*b)^2 * D p (y*b) b := by
  have hq := h.positive
  have hk : 0<p.k := sub_pos.mpr h.upper
  unfold FourCycles.Saddle.F K D
  field_simp
  ring

theorem Upper.numer (h : Upper p) {y b : ℝ} (hy : 0<y) (hb : 0<b) :
    W p y=S p y/(y*b)^2 * weight p (y*b) b := by
  have hq := h.positive
  have hh : y*b-p.A*b=(y-p.A)*b := by ring
  unfold W weight
  rw [hh,show y*b+b=(1+y)*b by ring]
  by_cases he : y=p.A
  · simp [he]
  have hd := sub_ne_zero.mpr he
  unfold Params.R Params.xNull g
  field_simp
  ring

namespace Flight
variable (u : Flight p)

def base (t : ℝ) := -FourCycles.Saddle.F p (u.y t)
def pressure (t : ℝ) := W p (u.y t)/u.base t
def pace (t : ℝ) := u.velocity (u.y t)/u.base t

theorem quotients (t : ℝ) {a b : ℝ} (hb : 0<b) (ha : a=u.y t*b) :
    u.base t=S p (u.y t)/a^2*D p a b ∧
    u.pressure t=weight p a b/D p a b ∧ u.pace t=u.v t*b^2/D p a b := by
  subst a
  have hy := u.pos t
  have hs : 0<S p (u.y t) := Real.rpow_pos_of_pos hy _
  have he := u.good.denom hy hb
  refine ⟨he,?_,?_⟩
  · rw [pressure,base,he,u.good.numer hy hb]
    exact mul_div_mul_left _ _ (by positivity)
  rw [pace,base,he,u.value]
  have ht : S p (u.y t)*u.v t/(u.y t)^2=S p (u.y t)/(u.y t*b)^2*(u.v t*b^2) := by field_simp
  rw [ht];exact mul_div_mul_left _ _ (by positivity)

theorem unbounded_bottom : Tendsto (fun t => S p (u.y t)/(u.y t)^2) atBot atTop := by
  have hk : p.k<1 := by unfold Params.k;linarith [u.good.positive]
  refine tendsto_atTop.2 fun B => ?_
  have he := u.bottom.const_mul B
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),u.bottom.eventually (gt_mem_nhds zero_lt_one)] with t ht hv
  have hy := u.pos t
  have hs : u.y t ≤ S p (u.y t) := by
    simpa [S] using Real.rpow_le_rpow_of_exponent_ge hy hv.le hk.le
  rw [le_div_iff₀ (sq_pos_of_pos hy)]
  linarith only [hs,mul_lt_mul_of_pos_right ht hy]

theorem limits {L : Filter ℝ} {x y : ℝ → ℝ} {a b v : ℝ}
    (hy : ∀ t, 0<y t) (he : ∀ t, x t=u.y t*y t)
    (hx' : Tendsto x L (𝓝 a)) (hy' : Tendsto y L (𝓝 b))
    (hs : Tendsto (fun t => S p (u.y t)/(x t)^2) L atTop)
    (hv : Tendsto (fun t => u.v t*(y t)^2) L (𝓝 v))
    (hp : 0<D p a b) (hW : (a-p.A*b)*(a+b)≠0) :
    Tendsto u.base L atTop ∧ Tendsto u.pressure L (𝓝 (weight p a b/D p a b)) ∧
      Tendsto u.pace L (𝓝 (v/D p a b)) := by
  have hc : Continuous (fun z : Plane => D p z.1 z.2) := by unfold D;fun_prop
  have hcw : ContinuousAt (fun z : Plane => weight p z.1 z.2) (a,b) := by unfold weight;fun_prop
  have hh := hx'.prodMk_nhds hy'
  have hD := (hc.tendsto _).comp hh
  have hF := hcw.tendsto.comp hh
  have hu (t) := u.quotients t (hy t) (he t)
  refine ⟨?_,(hF.div hD hp.ne').congr' (.of_forall fun t => (hu t).2.1.symm),
    (hv.div hD hp.ne').congr' (.of_forall fun t => (hu t).2.2.symm)⟩
  refine (hs.atTop_mul_pos hp hD).congr' (.of_forall fun t => (hu t).1.symm)
end Flight
end Chambers.Bautin.Sky
