/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/

import HingeGust261
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge.Ore
namespace Gust
open FourCycles

variable {p:Vec} {a:Plane} {c x:ℝ}
theorem positive 
    {f : Plane → Plane} {τ D : ℝ → ℝ} (ht : 0 < τ c)
    (ht' : DifferentiableAt ℝ τ c) (hd : DifferentiableAt ℝ D c)
    (ha' : a=0) (hx:0<x) (hy:0<x+D c) (hp:0<d p) (hv : 0 < ((tilted p c).eval (launch a x)).2)
    (ha : ∀ᶠ u in 𝓝 c, f (u,0) = launch a x)
    (hb : ∀ᶠ u in 𝓝 c, f (u,τ u) = launch a (x+D u))
    (hc : ∀ t ∈ Icc 0 (τ c), ContDiffAt ℝ 2 f (c,t))
    (hode : ∀ t ∈ Icc 0 (τ c), ∀ᶠ w in 𝓝 (c,t),
      HasDerivAt (fun s => f (w.1,s)) ((tilted p w.1).eval (f w)) w.2) :
    0 < deriv D c := by
  let F := (tilted p c)
  let z := fun t => f (c,t)
  let ξ := fun t => fderiv ℝ f (c,t) (1,0)
  let V := F.eval (launch a (x+D c))
  have h₀ : 0 ∈ Icc 0 (τ c) := ⟨le_rfl,ht.le⟩
  have h₁ : τ c ∈ Icc 0 (τ c) := ⟨ht.le,le_rfl⟩
  have z₀ : z 0 = launch a x := ha.self_of_nhds
  have z₁ : z (τ c) = launch a (x+D c) := hb.self_of_nhds
  have dz (t : ℝ) (h : t ∈ Icc 0 (τ c)) : HasDerivAt z (F.eval (z t)) t :=
    (hode t h).self_of_nhds
  have dξ (t : ℝ) (h : t ∈ Icc 0 (τ c)) :
      HasDerivAt ξ (Retention.jac F (z t) (ξ t) + force p (z t)) t :=
    column (hc t h) (hode t h)
  have ξ₀ : ξ 0 = 0 := by
    have h := ((hc _ h₀).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c
      ((hasDerivAt_id c).prodMk (hasDerivAt_const c (0:ℝ)))
    exact h.unique ((hasDerivAt_const c (launch a x)).congr_of_eventuallyEq ha)
  have ξ₁ : ξ (τ c) + deriv τ c • V = (deriv D c,0) := by
    have h := ((hc _ h₁).differentiableAt (by norm_num)).hasFDerivAt
    have h' := h.comp_hasDerivAt c ((hasDerivAt_id c).prodMk ht'.hasDerivAt)
    have h'' := (launch_deriv a (x+D c)).scomp c (hd.hasDerivAt.const_add x)
    have heq := h'.unique (h''.congr_of_eventuallyEq hb)
    have ht₁ := h.comp_hasDerivAt (τ c) ((hasDerivAt_const (τ c) c).prodMk (hasDerivAt_id (τ c)))
    have he : fderiv ℝ f (c,τ c) (0,1) = V := (ht₁.unique (dz _ h₁)).trans (congrArg _ z₁)
    rw [show (1,deriv τ c) = ((1,0):Plane) + deriv τ c • ((0,1):Plane) by simp,
      map_add,map_smul,he] at heq
    simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero] using heq
  let b := fun t => F.trace (z t)
  let w := fun t => Real.exp (-(∫ s in 0..t, b s))
  have hcont (t : ℝ) (h : t ∈ Icc 0 (τ c)) : ∀ᶠ s in 𝓝 t, ContinuousAt b s := by
    have htr : Continuous F.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
    have hx' : ContinuousAt (fun u => (c,u)) t := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hx'.eventually ((hc _ h).eventually (by simp))] with s hs
    exact htr.continuousAt.comp (hs.continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl)
  have dw (t : ℝ) (h : t ∈ Icc 0 (τ c)) : HasDerivAt w (w t * -b t) t := by
    have h' := hcont t h
    obtain ⟨l,r,ht₁,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp h'
    have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (fun s hs => hu hs) t ht₁
    have hi : ContinuousOn b (uIcc 0 t) := by
      rw [uIcc_of_le h.1]
      exact fun s hs => (hcont s ⟨hs.1,hs.2.trans h.2⟩).self_of_nhds.continuousWithinAt
    exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable hm h'.self_of_nhds).neg.exp
  let A := fun t => w t * wedge (F.eval (z t)) (ξ t)

  let Y:=fun t=> -A t-w t*H p (z t)
  let B:=fun t=>w t*fee p (z t)
  have dY(t:ℝ) (h:t∈uIcc 0 (τ c)):HasDerivAt Y (B t) t:=by
    rw [uIcc_of_le ht.le] at h
    have he:HasDerivAt (-A) (w t*wedge (force p (z t)) (F.eval (z t))) t:=by
      convert! ((dw t h).mul (Retention.variation_rate F (dz t h) (dξ t h))).neg using 1
      dsimp [b,wedge]
      ring
    apply (he.fun_sub ((dw t h).fun_mul (slope p (dz t h)))).congr_deriv
    dsimp only [B,b,F]
    rw [adjusted p c]
    ring
  have hh:Continuous (mark p):=by unfold mark;fun_prop
  have he:Continuous (fee p):=by unfold fee;fun_prop
  have bc:ContinuousOn B (Icc 0 (τ c)):=fun t h=>
    ((dw t h).continuousAt.mul (he.continuousAt.comp (dz t h).continuousAt)).continuousWithinAt
  have hl:0<mark p (z 0):=by simp [z₀,mark,ha',launch,hx,hp]
  have hq:HasDerivAt (fun t=>(z t).2) (F.eval (z 0)).2 0:=(dz 0 h₀).snd
  have hj:∀ᶠ t in 𝓝[>] (0:ℝ),0<(z t).2:=by
    have hx:=Ascend.Basin.Vale.rose hq (by rwa [z₀])
    simpa [z₀,ha',launch] using hx
  have hpos:0<∫t in 0..τ c,B t:=by
    apply intervalIntegral.integral_pos ht bc
    · intro t _;unfold B fee w;positivity
    obtain ⟨t,hj,hh,hu⟩:=(hj.and ((((hh.continuousAt.comp (dz 0 h₀).continuousAt).eventually_const_lt hl).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT ht))).exists
    exact ⟨t,Ioo_subset_Icc_self hu,mul_pos (Real.exp_pos _) (mul_pos (sq_pos_of_pos hj) (sq_pos_of_pos hh))⟩
  rw [←uIcc_of_le ht.le] at bc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dY bc.intervalIntegrable] at hpos
  have hv':0<V.2:=by unfold V;rw [ha'];exact (axis ..).line _ hy
  have hval:Y (τ c)-Y 0=(w (τ c)*V.2)*deriv D c:=by
    have ho (r:ℝ):H p (launch a r)=0:=by simp [H,ha',launch]
    unfold Y A
    rw [z₀,z₁,ξ₀,ho,ho,show ξ (τ c) = (deriv D c,0) - deriv τ c • V from eq_sub_of_add_eq ξ₁]
    dsimp [V,wedge]
    ring
  rw [hval] at hpos
  exact pos_of_mul_pos_right hpos (mul_pos (Real.exp_pos _) hv').le

end Gust
end Chambers.Hinge.Ore