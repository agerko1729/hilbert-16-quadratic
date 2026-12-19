import SkiesYewForce261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Yew
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {A B y:ℝ}

variable {s t d e:ℝ} {b:ℝ→ℝ} {v:Flight p}
local notation "I" => Ioi (0:ℝ)
def integral (a:ℝ) (f:ℝ→ℝ) (x:ℝ) := ∫ t in a..x,f t
theorem integralD {f:ℝ→ℝ} (hs:s∈I) (ht:t∈I) (hf:∀x∈I,ContinuousAt f x):
    HasDerivAt (integral s f) (f t) t:=by
  have hc:ContinuousOn f I:=fun x hx=>(hf x hx).continuousWithinAt
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    exact hc.mono (fun x hx=>(lt_min (show 0<s from hs) ht).trans_le hx.1)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc t ht
  · exact hf t ht
theorem linear (s x:ℝ) (a b:ℝ→ℝ) (hs:s∈I) (ha:∀t∈I,ContinuousAt a t)
    (hb:∀t∈I,ContinuousAt b t) :
    ∃f:ℝ→ℝ,f s=x ∧ ∀t∈I,HasDerivAt f (a t*f t+b t) t:=by
  let A:=fun t=>Real.exp (integral s a t)
  let B:=integral s (fun t=>b t/A t)
  have hA (t:ℝ) (ht:t∈I):HasDerivAt A (A t*a t) t:=(integralD hs ht ha).exp
  have hp (t:ℝ):0<A t:=Real.exp_pos _
  have hB (t:ℝ) (ht:t∈I):HasDerivAt B (b t/A t) t:=by
    apply integralD hs ht
    exact fun u hu=>(hb u hu).div (hA u hu).continuousAt (hp u).ne'
  refine ⟨fun t=>A t*(B t+x),by simp [A,B,integral],fun t ht=>?_⟩
  apply ((hA _ ht).fun_mul ((hB _ ht).add_const _)).congr_deriv
  dsimp only;have he:=hp t;field_simp

def factor (v:Flight p) (y:ℝ):=(1+2*p.q)/y+(1+y)/y*(y-p.A)/speed v y
def debt (v:Flight p) (d e y:ℝ):=d+e*y-y*(1+y)/speed v y
theorem split (v:Flight p) (d e b:ℝ) (hy:0<y):flow v d e b y=factor v y*b+debt v d e y:=by
  unfold flow mass factor debt
  have hs:speed v y≠0:=(v.run_pos hy).ne'
  field_simp;ring
theorem velocity (v:Flight p) (hy:0<y):ContinuousAt (speed v) y:=by
  have he:=(v.tangent_rate hy).continuousAt
  unfold speed Flight.run;fun_prop
theorem regular (v:Flight p) (hy:0<y):ContinuousAt (factor v) y∧ContinuousAt (debt v d e) y:=by
  have he:=velocity v hy
  have hs:speed v y≠0:=(v.run_pos hy).ne'
  unfold factor debt; constructor <;>fun_prop (disch:=positivity)
theorem launch (v:Flight p) (d e:ℝ) (hs:0<s) (B:ℝ):∃b:ℝ→ℝ,b s=B∧∀y,0<y→HasDerivAt b (flow v d e (b y) y) y:=by
  obtain ⟨b,hb,hg⟩:=linear s B (factor v) (debt v d e) hs (fun _ hy=>(regular (d:=d) (e:=e) v hy).1)
    (fun _ hy=>(regular v hy).2)
  exact ⟨b,hb,fun y hy=>by rw [split v _ _ _ hy];exact hg y hy⟩
def pole (p:Params) (y:ℝ):=y^2/(y-p.A)
def boost (p:Params) (y:ℝ):=y*(2*p.q*y+(1-2*p.q)*p.A)/(y-p.A)^2
theorem poleD (v:Flight p) (hy:0<y) (hn:y≠p.A):
    HasDerivAt (pole p) (flow v d e (pole p y) y-(d+e*y+boost p y)) y:=by
  apply (((hasDerivAt_id' y).pow 2).fun_div ((hasDerivAt_id' y).sub_const _) (sub_ne_zero.mpr hn)).congr_deriv
  unfold flow mass pole boost
  have hs:speed v y≠0:=(v.run_pos hy).ne'
  have hr:=sub_ne_zero.mpr hn
  dsimp;field_simp;ring
theorem sweep (hp:Area p) (hd:0<d) (he:0<e) (hs:0<s) (ht:s<t) (hn:p.A∉Icc s t)
    (hg:∀y,0<y→HasDerivAt b (flow v d e (b y) y) y) (hb:pole p s≤b s):pole p t<b t:=by
  let w:=fun y=>Real.exp (-integral s (factor v) y)
  let X:=fun y=>w y*(b y-pole p y)
  have hv(y)(hy:y∈Icc s t):HasDerivAt X (w y*(d+e*y+boost p y)) y:=by
    have hY:=hs.trans_le hy.1
    have hh:HasDerivAt w (w y*(-factor v y)) y:=(integralD hs hY (fun _ hz=>(regular (d:=d) (e:=e) v hz).1)).neg.exp
    apply (hh.fun_mul ((hg y hY).fun_sub (poleD (d:=d) (e:=e) v hY (fun e=>hn (e ▸ hy))))).congr_deriv
    rw [split v d e (b y) hY,split v d e (pole p y) hY];ring
  have ha:StrictMonoOn X (Icc s t):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy=>(hv y hy).continuousAt.continuousWithinAt)
    intro y hy
    have hy:=interior_subset hy
    rw [(hv y hy).deriv]
    have he₁:0<1-2*p.q:=by linarith only [hp.high]
    have he₂:=hp.pos;have he₃:=v.good.positive
    have hY:=hs.trans_le hy.1
    have he₄:y-p.A≠0:=sub_ne_zero.mpr (fun e=>hn (e ▸ hy))
    unfold w boost;positivity
  have hg:=ha (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  exact sub_pos.mp (pos_of_mul_pos_right (lt_of_le_of_lt (show 0≤X s from mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hb)) hg) (Real.exp_pos _).le)
end Chambers.Skies.Median.Haven.Yew