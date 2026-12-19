import AscendDuneCoursePoly261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

local notation "I" => Ioo (0:ℝ) 1
def integral (a:ℝ) (f:ℝ→ℝ) (x:ℝ) := ∫ t in a..x,f t
theorem integralD {f:ℝ→ℝ} (hs:s∈I) (ht:t∈I) (hf:∀x∈I,ContinuousAt f x):
    HasDerivAt (integral s f) (f t) t:=by
  have hc:ContinuousOn f I:=fun x hx=>(hf x hx).continuousWithinAt
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    exact hc.mono (fun x hx=>⟨(lt_min hs.1 ht.1).trans_le hx.1,hx.2.trans_lt (max_lt hs.2 ht.2)⟩)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc t ht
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
def speed (p:Params) (x:ℝ):=(1+p.q-p.k*x)/(1+x)
theorem speed_eq (p:Params) : speed p p.A=(wind p).1:=by
  change _= -(p.k*p.A-1-p.q)/(1+p.A)
  unfold speed;ring
theorem speed_pos (h:Sun p) (ht:t∈I):0<speed p t:=by
  have he:=h.left
  unfold speed Params.k
  have hh:=mul_pos he ht.1
  exact div_pos (by linarith only [ht.2,he,hh]) (add_pos zero_lt_one ht.1)
theorem speed_C (p:Params) (ht:t∈I):ContinuousAt (speed p) t:=by
  have hh:=ht.1
  unfold speed;fun_prop (disch:=positivity)
end Course
end Chambers.Ascend.Dune
