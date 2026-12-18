import TestPair261
import FourCycles.OppositeChart
open Set
noncomputable section
namespace Chambers.Tests
open FourCycles
open FourCycles.Perko (Chart)
open Offset (Raw)

def chart (p : Raw) : Chart := ⟨p.q,p.B,p.C,p.d,p.e,p.j,p.g⟩
theorem spec (p : Raw) : field p.make = (chart p).field := by simp [field,Raw.make,chart,Chart.field]

theorem roots {p : Raw} (hn : 0 < p.N) : Nonempty (chart p).Roots := by
  have hB := left_ne_zero_of_mul (left_ne_zero_of_mul hn.ne')
  let u := p.d/p.B
  let v := p.N/p.B^2
  have hv : 0 < v := div_pos hn (sq_pos_of_ne_zero hB)
  let x := Real.sqrt (u^2+4*v)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : x^2 = u^2+4*v := Real.sq_sqrt (by positivity)
  refine ⟨⟨(x-u)/2,(x+u)/2,by nlinarith,by nlinarith,hB,?_,?_⟩⟩
  · change p.d=p.B*((x+u)/2-(x-u)/2)
    unfold u; field_simp; ring
  have hh : (x+u)/2*((x-u)/2)=v := by linarith only [he]
  change (1+2*p.q)*p.g=p.B*((x+u)/2)*((x-u)/2)
  rw [mul_assoc,hh]
  unfold v Raw.N; field_simp

namespace Roots
variable {c : Chart} (w : c.Roots) {m n : Plane} {s : ℝ}

theorem scalar (z : Plane) : w.params.field.trace (w.change.map z)=w.change.scale*c.field.trace z := by
  rw [w.trace]
  change _ = (c.B*w.s)⁻¹ * _
  ring

theorem back (hs : s ≠ 0) (h : Signed w.params.field (w.change.map m) s) :
    Signed c.field m (s*c.B) := by
  have hc : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z + 0)
    unfold Perko.Mat.apply; fun_prop
  apply (h.pull w.change hc (scalar w m)).rescale
  change 0 < s*c.B*(s*(c.B*w.s)⁻¹)
  have he : s*c.B*(s*(c.B*w.s)⁻¹)=s^2/w.s := by
    have hb := w.B_ne
    have hv := w.hs.ne'
    field_simp
  rw [he]
  exact div_pos (sq_pos_of_ne_zero hs) w.hs

theorem mot (h : 0 < m.2) : 0 < (w.change.map m).2 := by
  rw [w.ordinate]; exact div_pos h w.hs
theorem neg (h : n.2 < 0) : (w.change.map n).2 < 0 := by
  rw [w.ordinate]; exact div_neg_of_neg_of_pos h w.hs
end Roots

variable {p : Raw} {m n : Plane}

theorem one_raw (hn : 0 < p.N) (hq : p.q < 0) (ha : p.B^2+4*(1-p.q)*p.C < 0)
    (he : vel p.make m=0) (hm : 0 < m.2) (hv : vel p.make n=0) (hl : n.2 < 0) :
    Signed (field p.make) m p.B ∧ Signed (field p.make) n (-p.B) := by
  obtain ⟨w⟩ := roots hn
  rw [←field_eval,spec] at he hv
  rw [spec]
  have hh : w.params.oneDirection := by
    refine ⟨div_pos w.hr w.hs,.inl hq,?_,?_⟩
    · intro e
      change p.q = -(1/2) at e
      have h : 1+2*p.q ≠ 0 := w.P_ne
      apply h; linarith
    change 1+4*(1-p.q)*(p.C/p.B^2)<0
    have hB : p.B ≠ 0 := w.B_ne
    rw [show 1+4*(1-p.q)*(p.C/p.B^2) = (p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
    exact div_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hB)
  obtain ⟨h₁,h₂⟩ := one_both hh hq (w.change.equilibrium he) (Roots.mot w hm)
    (w.change.equilibrium hv) (Roots.neg w hl)
  exact ⟨by simpa only [one_mul,chart] using Roots.back w (by norm_num) h₁,
    by simpa only [neg_one_mul,chart] using Roots.back w (by norm_num) h₂⟩

theorem three_raw (hn : 0 < p.N) (hq : 0 < p.q) (hq' : p.q < 1) (ha : 0 < p.C)
    (he : vel p.make m=0) (hm : 0 < m.2) (hv : vel p.make n=0) (hl : n.2 < 0)
    (hs : Present (field p.make) m) (ht : Present (field p.make) n) :
    Signed (field p.make) m (-p.B) ∧ Signed (field p.make) n p.B := by
  obtain ⟨w⟩ := roots hn
  rw [←field_eval,spec] at he hv
  rw [spec] at hs ht ⊢
  have hh : w.params.indefinite :=
    ⟨div_pos w.hr w.hs,div_pos ha (sq_pos_of_ne_zero w.B_ne),hq,hq'⟩
  obtain ⟨h₁,h₂⟩ := three_both hh (w.change.equilibrium he) (Roots.mot w hm)
    (w.change.equilibrium hv) (Roots.neg w hl) (hs.map w.change (Roots.scalar w m))
    (ht.map w.change (Roots.scalar w n))
  exact ⟨by simpa only [neg_one_mul,chart] using Roots.back w (by norm_num) h₁,
    by simpa only [one_mul,chart] using Roots.back w (by norm_num) h₂⟩

end Chambers.Tests
