/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import InletColumn261
/-! Moving the launch cancels the endpoint term of the
    adjoint correction, without any neutrality assumption. -/
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Inlet.Hit
open FourCycles (launch rayReturn wedge Field Poly)
open Wheel (peg)
variable {l g:Coeff} {b x T:ℝ} {z:ℝ→Plane}

structure Lap (l:Coeff) (x T:ℝ) (z:ℝ→Plane):Prop where
  pos:0<T
  start:z 0=peg x
  stop:z T=peg x
  ode:∀t∈Icc 0 T,HasDerivAt z ((field l).eval (z t)) t

def Favors (l g:Coeff) (x b:ℝ):=∀T z,Lap l x T z →
  ∃S R:ℝ→ℝ,S 0=b*((field l).eval (peg x)).2 ∧ S T=S 0 ∧
    (∀t∈Icc 0 T,HasDerivAt S (tr l (z t)*S t+wedge (vel g (z t)) (vel l (z t))+R t) t) ∧
    ContinuousOn R (Icc 0 T) ∧ (∀t∈Icc 0 T,0≤R t) ∧ ∃t∈Icc 0 T,0<R t

theorem negative {f:Plane→Plane} {τ L:ℝ→ℝ} (ht:0<τ 0)
    (ht':DifferentiableAt ℝ τ 0) (hd:DifferentiableAt ℝ L 0)
    (hz:L 0=0) (hv:0<((field l).eval (peg x)).2)
    (ha:∀ᶠ u in 𝓝 0, f (u,0)=peg (x+u*b))
    (hb:∀ᶠ u in 𝓝 0, f (u,τ u)=peg (x+u*b+L u))
    (hc:∀ t∈Icc 0 (τ 0),ContDiffAt ℝ 2 f (0,t))
    (hode:∀ t∈Icc 0 (τ 0),∀ᶠ w in 𝓝 (0,t),
      HasDerivAt (fun s => f (w.1,s)) ((field (l+w.1 • g)).eval (f w)) w.2)
    (hh:Favors l g x b):deriv L 0<0:=by
  let F := field l
  let z := fun t => f (0,t)
  let ξ := fun t => fderiv ℝ f (0,t) (1,0)
  let V := F.eval (peg x)
  have h₀ : 0 ∈ Icc 0 (τ 0) := ⟨le_rfl,ht.le⟩
  have h₁ : τ 0 ∈ Icc 0 (τ 0) := ⟨ht.le,le_rfl⟩
  have z₀ : z 0 = peg x := by simpa using ha.self_of_nhds
  have z₁ : z (τ 0) = peg x := by simpa [hz] using hb.self_of_nhds
  have dz (t : ℝ) (h : t ∈ Icc 0 (τ 0)) : HasDerivAt z (F.eval (z t)) t :=by
    simpa using (hode t h).self_of_nhds
  have dξ (t : ℝ) (h : t ∈ Icc 0 (τ 0)) :
      HasDerivAt ξ (FourCycles.Retention.jac F (z t) (ξ t)+(field g).eval (z t)) t :=
    column (hc t h) (hode t h)
  have hx:HasDerivAt (fun u:ℝ=>x+u*b) b 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add x
  have ξ₀ : ξ 0 = (b,0) := by
    have h := ((hc _ h₀).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))) rfl
    exact h.unique ((hx.prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))).congr_of_eventuallyEq ha)
  have ξ₁ : ξ (τ 0) + deriv τ 0 • V = (b+deriv L 0,0) := by
    have h := ((hc _ h₁).differentiableAt (by norm_num)).hasFDerivAt
    have h' := h.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℝ)).prodMk ht'.hasDerivAt)
    have h'' := (hx.add hd.hasDerivAt).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
    have heq := h'.unique (h''.congr_of_eventuallyEq hb)
    have ht₁ := h.comp_hasDerivAt (τ 0) ((hasDerivAt_const (τ 0) (0:ℝ)).prodMk (hasDerivAt_id (τ 0)))
    have he : fderiv ℝ f (0,τ 0) (0,1) = V := (ht₁.unique (dz _ h₁)).trans (congrArg _ z₁)
    rw [show (1,deriv τ 0) = ((1,0):Plane) + deriv τ 0 • ((0,1):Plane) by simp,map_add,map_smul,he] at heq
    exact heq
  let trF := fun t => F.trace (z t)
  let w := fun t => Real.exp (-(∫ s in 0..t, trF s))
  have hcont (t : ℝ) (h : t ∈ Icc 0 (τ (0:ℝ))) : ∀ᶠ s in 𝓝 t, ContinuousAt trF s := by
    have htr : Continuous F.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
    have hx' : ContinuousAt (fun u => ((0:ℝ),u)) t := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hx'.eventually ((hc _ h).eventually (by simp))] with s hs
    exact htr.continuousAt.comp (hs.continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl)
  have dw (t : ℝ) (h : t ∈ Icc 0 (τ (0:ℝ))) : HasDerivAt w (w t * -trF t) t := by
    have h' := hcont t h
    obtain ⟨l,r,ht₁,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp h'
    have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (fun s hs => hu hs) t ht₁
    have hi : ContinuousOn trF (uIcc 0 t) := by
      rw [uIcc_of_le h.1]
      exact fun s hs => (hcont s ⟨hs.1,hs.2.trans h.2⟩).self_of_nhds.continuousWithinAt
    exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable hm h'.self_of_nhds).neg.exp

  obtain ⟨S,R,hS,hS',dS,hR,hR',u,hu,hu'⟩:=hh _ _ ⟨ht,z₀,z₁,dz⟩
  let A:=fun t=>w t*(wedge (F.eval (z t)) (ξ t)+S t)
  let B:=fun t=>w t*R t
  have dA (t:ℝ) (h:t∈uIcc 0 (τ 0)):HasDerivAt A (B t) t:=by
    rw [uIcc_of_le ht.le] at h
    convert! (dw t h).mul ((FourCycles.Retention.variation_rate F (dz t h) (dξ t h)).add (dS t h)) using 1
    dsimp [trF,F,B]
    rw [field_trace,field_eval,field_eval]
    unfold wedge;ring
  have bc:ContinuousOn B (Icc 0 (τ 0)):=ContinuousOn.mul (fun t h=>(dw t h).continuousAt.continuousWithinAt) hR
  have hpos:0<∫t in 0..τ 0,B t:=by
    apply intervalIntegral.integral_pos ht bc
    · intro t ht;exact mul_nonneg (Real.exp_pos _).le (hR' _ ⟨ht.1.le,ht.2⟩)
    exact ⟨u,hu,mul_pos (Real.exp_pos _) hu'⟩
  rw [←uIcc_of_le ht.le] at bc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dA bc.intervalIntegrable] at hpos
  have he:A (τ 0)-A 0= -(w (τ 0)*V.2*deriv L 0):=by
    unfold A
    rw [z₁,z₀,ξ₀,eq_sub_of_add_eq ξ₁,hS',hS]
    dsimp [V,wedge,F];ring
  rw [he,neg_pos] at hpos
  exact neg_of_mul_neg_right hpos (mul_pos (Real.exp_pos _) hv).le
end Chambers.Sct.Inlet.Hit
