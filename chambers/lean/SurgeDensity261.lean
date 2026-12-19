/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import SurgeLine261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
namespace Fold
open Ascend.Basin.Shove (Key)
variable {v:Key} {t:ℝ}
namespace Book
open MeasureTheory
variable (g:Book v)
def density (t:ℝ):=Real.exp (-(∫ s in 0..t,(field v.1.1).trace (g.run s)))
theorem dweight (ht:t∈Icc 0 (g.τ v)):HasDerivAt g.density (g.density t * -tr v.1.1 (g.run t)) t:=by
  let F:=field v.1.1
  let b:=fun t=>F.trace (g.run t)
  let w:=g.density
  have hcont (t : ℝ) (h : t ∈ Icc 0 (g.τ v)) : ∀ᶠ s in 𝓝 t, ContinuousAt b s := by
    have htr : Continuous F.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
    have hx' : ContinuousAt (fun u => (v,u)) t := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hx'.eventually ((g.nice _ h).eventually (by simp))] with s hs
    exact htr.continuousAt.comp (hs.continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl)
  have dw (t : ℝ) (h : t ∈ Icc 0 (g.τ v)) : HasDerivAt w (w t * -b t) t := by
    have h' := hcont t h
    obtain ⟨l,r,ht₁,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp h'
    have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (fun s hs => hu hs) t ht₁
    have hi : ContinuousOn b (uIcc 0 t) := by
      rw [uIcc_of_le h.1]
      exact fun s hs => (hcont s ⟨hs.1,hs.2.trans h.2⟩).self_of_nhds.continuousWithinAt
    exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable hm h'.self_of_nhds).neg.exp
  rw [←field_trace];exact dw t ht
theorem startWeight:g.density 0=1:=by simp [density]
end Book
end Fold
end Chambers.Rock.Surge