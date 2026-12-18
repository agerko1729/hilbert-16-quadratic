/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.SmoothChange
import FourCycles.Passage
import FourCycles.Transfer

/-!
Time reversal at a physical contact. The proof of the construction
of the return adapts Conjugacy.returnAt in SmoothChange.lean in
agerko1729/hilbert-16-quadratic at 6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
We also keep the inverse-germ identity, which is needed at order three.
-/
namespace ChamberInputs
open FourCycles Set Filter
open scoped Topology

variable {F G : FourCycles.Field} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}

theorem reverse_cubic (e : Conjugacy F G) (h : ReturnAt F Γ P r)
    (hs : e.scale < 0) (hc : ContDiff ℝ 3 e.map) (ht : Contact P r) :
    ∃ Q : ℝ → ℝ, ReturnAt G (e.map '' Γ) Q r ∧ Contact Q r ∧
      iteratedDeriv 3 (Q-id) r = -iteratedDeriv 3 (P-id) r := by
  have hn : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  have he := (h.smooth.differentiableAt hn).hasDerivAt.hasFDerivAt_equiv h.deriv_pos.ne'
  let Q := h.smooth.localInverse he hn
  have hq : Q r = r := by simpa only [h.fixed] using h.smooth.localInverse_apply_image he hn
  have hsQ : ContDiffAt ℝ 3 Q r := by simpa only [h.fixed] using h.smooth.to_localInverse he hn
  have hid : P ∘ Q =ᶠ[𝓝 r] id := by
    have hz := (h.smooth.hasStrictFDerivAt' he hn).eventually_right_inverse
    rw [h.fixed] at hz
    exact hz
  have he' : Q ∘ P =ᶠ[𝓝 r] id :=
    (h.smooth.hasStrictFDerivAt' he hn).eventually_left_inverse
  have hg : id ∘ id =ᶠ[𝓝 r] (Q ∘ id) ∘ P := he'.symm
  have hq1 : deriv Q r = 1 := by
    have hz := hid.deriv_eq
    rw [deriv_comp r (hq.symm ▸ h.smooth.differentiableAt hn) (hsQ.differentiableAt hn),
      hq,deriv_id,ht.tangent,one_mul] at hz
    exact hz
  have hh := return_transfer (MI:=id) (MO:=Q) (χ:=id) contDiffAt_id hsQ contDiffAt_id
    h.smooth (by simp) (by simp [hq1]) hg ht.fixed ht.tangent ht.flat
  have hneg : id-Q = -(Q-id) := (neg_sub _ _).symm
  simp only [id_eq,deriv_id,hq1,one_pow,one_mul,div_one,hneg, iteratedDeriv_neg] at hh
  have hq2 : iteratedDeriv 2 Q r = 0 := by
    rw [←displacement_higher (n:=2) (by decide) (hsQ.of_le (by norm_num))]
    exact neg_eq_zero.mp hh.2.2.1
  have hq3 : iteratedDeriv 3 (Q-id) r = -iteratedDeriv 3 (P-id) r := by
    rw [displacement_higher (n:=3) (by decide) h.smooth, hh.2.2.2,neg_neg]
  obtain ⟨σ,l,u,hr,hσ,hsm,hinj,htr,hev⟩ := h.chart
  have hm : (e.map ∘ σ) r ∈ e.map '' Γ := mem_image_of_mem _ hσ
  have hsm' : ContDiffOn ℝ 3 (e.map ∘ σ) (Ioo l u) := hc.comp_contDiffOn hsm
  have hinj' : InjOn (e.map ∘ σ) (Ioo l u) :=
    fun _ ha _ hb hy => hinj ha hb (e.map.injective hy)
  have ht' := e.transverse ((hsm.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt hn) htr
  refine ⟨Q,⟨e.periodic h.periodic,hq,hsQ,e.map ∘ σ,l,u,hr,hm,hsm',hinj',ht',?_⟩,
    ⟨hq,hq1,hq2⟩,hq3⟩
  have hz : Tendsto Q (𝓝 r) (𝓝 r) := by simpa only [hq] using hsQ.continuousAt.tendsto
  filter_upwards [hz.eventually (isOpen_Ioo.mem_nhds hr), hz.eventually hev, hid] with x hx hv hi
  refine ⟨hx, ?_⟩
  have ha := e.firstHit_reverse hs hv.2
  change P (Q x) = x at hi
  rw [hi, image_image] at ha
  exact ha

end ChamberInputs
