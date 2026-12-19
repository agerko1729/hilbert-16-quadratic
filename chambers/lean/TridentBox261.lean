/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- An affine rectangle for every physical return with the indicated multiplier. -/
import TridentSupport261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles Confinement One.Stable Ascend
open Offset (Raw)
open Chambers.Affine (sizes)
open Bautin (model)
variable {p:Params} {m:Plane}
open Ascend.Basin (Area axis_zero)
open FourCycles.Oblique (NegativeFrame)
variable (s:NegativeFrame p)

variable {L:Loop p.field} {b:ℝ}

def span (p : Params) (b : ℝ) := 1+(|1-p.A|+b+|p.C| *b^2+|p.e| *b+|p.j|)/(-p.q)

theorem span_unit (h : p.q<0) (hb : 0 ≤ b) : 1 ≤ span p b := by
  unfold span; have := neg_pos.mpr h
  exact le_add_of_nonneg_right (by positivity)

theorem cauchy (h : p.q<0) {z : Plane} (hy : 0 ≤ z.2) (hb : z.2 ≤ b)
    (he : (p.field.eval z).1=0) : |z.1| ≤ span p b := by
  have hq := neg_pos.mpr h
  have hv := hy.trans hb
  by_cases hx : |z.1| ≤ 1
  · exact hx.trans (span_unit h hv)
  have ht : 1 < |z.1| := lt_of_not_ge hx
  have hs : 0 < |z.1| := zero_lt_one.trans ht
  rw [p.field_eval] at he
  have h₀ : |(1-p.A+z.2)*z.1| ≤ (|1-p.A|+b)*|z.1| := by
    rw [abs_mul]
    gcongr
    linarith only [abs_add_le (1-p.A) z.2,abs_of_nonneg hy,hb]
  have h₁ : |p.C*z.2^2| ≤ |p.C| *b^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg z.2)];gcongr
  have h₂ : |p.e*z.2| ≤ |p.e| *b := by rw [abs_mul,abs_of_nonneg hy];gcongr
  have hu : -p.q*|z.1| ≤ |1-p.A|+b+|p.C| *b^2+|p.e| *b+|p.j| := by
    apply le_of_mul_le_mul_right _ hs
    have hr := le_mul_of_one_le_right (show 0 ≤ |p.C| *b^2+|p.e| *b+|p.j| by positivity) ht.le
    rw [mul_assoc,←pow_two,sq_abs]
    dsimp only [Prod.fst] at he
    linarith only [he,h₀,h₁,h₂,hr,le_abs_self ((1-p.A+z.2)*z.1),
      le_abs_self (p.C*z.2^2),le_abs_self (p.e*z.2),le_abs_self p.j]
  unfold span
  have hh:|z.1| ≤ (|1-p.A|+b+|p.C| *b^2+|p.e| *b+|p.j|)/(-p.q):=(le_div_iff₀ hq).mpr (by rw [mul_comm];exact hu)
  linarith only [hh]

theorem abscissa (h : p.q<0) (ht : ∀ z∈range L.z, 0 ≤ z.2 ∧ z.2 ≤ b) :
    ∀ z ∈ range L.z, |z.1| ≤ span p b := by
  obtain ⟨w,⟨t,rfl⟩,hw⟩ := L.compact.exists_isMaxOn (range_nonempty _) (f:=fun z => z.1^2)
    ((continuous_fst.pow 2).continuousOn)
  have hm : IsLocalMax (fun s => (L.z s).1^2) t :=
    Filter.Eventually.of_forall fun s => hw (mem_range_self s)
  have hf : HasDerivAt (fun s => (L.z s).1) (p.field.eval (L.z t)).1 t := by
    simpa using! (L.ode t).hasFDerivAt.fst.hasDerivAt
  have he := hm.hasDerivAt_eq_zero (hf.fun_pow 2)
  obtain ⟨hl,hh⟩ := ht _ (mem_range_self t)
  have hz : |(L.z t).1| ≤ span p b := by
    by_cases hu : (L.z t).1=0
    · rw [hu,abs_zero]; exact zero_le_one.trans (span_unit h (hl.trans hh))
    apply cauchy h hl hh
    simpa [mul_eq_zero,hu] using he
  intro z hv
  refine le_trans ?_ hz
  rw [←sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
  exact hw hv


def crest:ℝ:= -Oblique.f p s.r/s.r
theorem heights (hA:0<p.A) (hq: -(1/2)<p.q)
    (hm:m∈p.field.good) (hy:0<m.2) (he:Surrounds (range L.z) m) (hp:∀ t,0<(L.z t).2):
    ∀ z∈range L.z,0<z.2 ∧ z.2≤crest s ∧ 0<(tilt s z).2:=by
  have hL:p.field.PeriodicOrbit (range L.z):=⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩
  have ha {z} (hz:z∈range L.z):0<(tilt s z).2:=
    Oblique.ordinate_pos p s.r s.root s.det.ne hL hm hy he (.inl hz)
  obtain ⟨_,⟨t,rfl⟩,ht⟩:=L.compact.exists_isMaxOn (range_nonempty _) continuous_snd.continuousOn
  have hl:IsLocalMax (fun u=>(L.z u).2) t:=Eventually.of_forall (fun u=>ht (mem_range_self u))
  have hx:=hl.hasDerivAt_eq_zero (L.ode t).snd
  rw [p.field_eval] at hx
  change (L.z t).1*(L.z t).2+p.A/(1+2*p.q)=0 at hx
  have hn:(L.z t).1<0:=neg_of_mul_neg_left (show (L.z t).1*(L.z t).2<0 by
    linarith only [hx,div_pos hA (show 0<1+2*p.q by linarith only [hq])]) (hp t).le
  have hu:=ha (mem_range_self t)
  simp only [tilt,Oblique.chart,negSign] at hu
  have hb:(L.z t).2≤crest s:=(le_div_iff₀ s.positive).mpr (by linarith only [hu,hn])
  rintro _ ⟨w,rfl⟩
  exact ⟨hp w,(ht (mem_range_self w)).trans hb,ha (mem_range_self w)⟩
end Chambers.Trident