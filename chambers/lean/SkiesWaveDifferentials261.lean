import SkiesWaveDecay261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Jet.Patch (line line_zero line_deriv)
variable {p:ℝ} {x:Box}
abbrev along (p:ℝ) (x:Box):=line x (drive p x)
theorem dA (p:ℝ) (x:Box):HasDerivAt (a ∘ along p x) (da p x) 0:=(line_deriv _ _).fst
theorem dB (p:ℝ) (x:Box):HasDerivAt (b ∘ along p x) (db p x) 0:=(line_deriv _ _).snd.fst
theorem dC (p:ℝ) (x:Box):HasDerivAt (c ∘ along p x) (dc p x) 0:=(line_deriv _ _).snd.snd
namespace Range
variable (h:Range p x)
include h
theorem dV:HasDerivAt (V ∘ along p x) (V' p x) 0:=by
  apply (((dA p x).mul (dB p x)).mul (dC p x)).congr_deriv
  simp only [Pi.mul_apply,comp_apply,along,line_zero,←h.changes.1];ring
theorem dS:HasDerivAt (S ∘ along p x) (S' p x) 0:=by
  apply (((dA p x).mul (dB p x)).sub (((dA p x).add (dB p x)).mul (dC p x))).congr_deriv
  simp only [Pi.add_apply,comp_apply,along,line_zero,←h.changes.2.1];ring
theorem dT:HasDerivAt (T ∘ along p x) (T' p x) 0:=by
  rw [←h.changes.2.2];exact ((dC p x).sub (dA p x)).sub (dB p x)
theorem timeD:HasDerivAt ((t p) ∘ along p x) (dt p x) 0:=by
  apply (((h.dT.const_mul (k p)).add_const 2).div_const (r p)).congr_deriv
  rw [h.align₁,mul_div_cancel_left₀ _ h.rp.ne']
theorem dL:HasDerivAt (L p ∘ along p x) (L' p x) 0:=by
  apply ((h.timeD.mul ((h.dS.div h.dV (by simpa [along] using h.vp.ne')).const_add p)).sub_const 1).congr_deriv
  simp only [comp_apply,along,line_zero,Pi.div_apply,h.rate];ring
theorem normD:HasDerivAt (normL p ∘ along p x) (-τ p*L' p x) 0:=by
  exact ((h.dL.const_mul (τ p)).const_sub p).congr_deriv (by ring)
theorem dSize (hs:L p x≤0):HasDerivAt (size p ∘ along p x) (size' p x) 0:=by
  have hp:=(h.np hs).ne'
  apply (h.dV.div (h.normD.pow 2) (by simpa [along] using pow_ne_zero 2 hp)).congr_deriv
  simp only [comp_apply,along,line_zero,Pi.pow_apply,size',Nat.cast_ofNat];field_simp;ring
theorem dG (z:ℝ):HasDerivAt (fun u=>G (along p x u) z) (change p x z) 0:=by
  simp only [expansion]
  exact (((h.dV.add (h.dS.mul_const z)).add (h.dT.mul_const (z^2))).add_const (z^3))
end Range
end Chambers.Skies.Median.Coast.Wave