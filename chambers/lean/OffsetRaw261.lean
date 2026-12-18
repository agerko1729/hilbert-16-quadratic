import OffsetNest261
import LineNormal261
open Set
noncomputable section
namespace Chambers.Offset
open Chambers.Affine
open FourCycles (DoubleParams)

structure Raw where
  q : ℝ
  B : ℝ
  C : ℝ
  d : ℝ
  e : ℝ
  j : ℝ
  g : ℝ

def form (p : DoubleParams) : Coeff :=
  ![p.j,1+p.K,p.e,p.q,-1,p.C,p.K/(1+2*p.q),0,0,0,1,0]

theorem form_field (p : DoubleParams) : field (form p) = p.field := by
  simp [field,form,DoubleParams.field,DoubleParams.chart,FourCycles.Perko.Chart.field]

namespace Raw
variable (p : Raw) (s : ℝ)

def make : Coeff := ![p.j,p.d,p.e,p.q,p.B,p.C,p.g,0,0,0,1,0]
def N : ℝ := p.B*(1+2*p.q)*p.g
def linear : Matrix2 := ((s,0),(0,-s*p.B))
def target : DoubleParams := ⟨p.q,p.C/p.B^2,-s^2*p.N,-s*p.e/p.B,s^2*p.j⟩

theorem transfer (hn : 0 < p.N) (hs : s ≠ 0) (hd : s*p.d=1-s^2*p.N) :
    Pushes (p.linear s) 0 (s • p.make) (form (p.target s)) := by
  have hh : p.B*(1+2*p.q) ≠ 0 := left_ne_zero_of_mul hn.ne'
  have hB := left_ne_zero_of_mul hh
  have hq := right_ne_zero_of_mul hh
  constructor
  · simp [linear,determinant,wedge,hB,hs]
  intro z
  simp only [ext_apply,pairH,smul_zero,add_zero,smul_hom]
  have hd' : 1 + -(s^2*p.N) = s*p.d := by linarith
  ext <;> simp [form,target,linear,make,act,hom,hd']
  · field_simp
  · unfold N; field_simp; ring

theorem positive (d : ℝ) (hn : 0 < p.N) : ∃ s : ℝ, 0 < s ∧ s*d=1-s^2*p.N := by
  let t := Real.sqrt (d^2+4*p.N)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : t^2 = d^2+4*p.N := Real.sq_sqrt (by positivity)
  have hh : d < t := by nlinarith
  refine ⟨(t-d)/(2*p.N),by positivity,?_⟩
  field_simp
  nlinarith only [he]

theorem choice (hn : 0 < p.N) {v : Plane} (hv : v.2 ≠ 0) :
    ∃ s, s ≠ 0 ∧ s*p.d=1-s^2*p.N ∧ 0 < (act (p.linear s) v).2 := by
  have hb : p.B ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn.ne')
  rcases lt_or_gt_of_ne (mul_ne_zero hb hv) with hu|hu
  · obtain ⟨s,hs,he⟩ := p.positive p.d hn
    exact ⟨s,hs.ne',he,by simpa [linear,act,mul_assoc] using mul_neg_of_pos_of_neg hs hu⟩
  obtain ⟨s,hs,he⟩ := p.positive (-p.d) hn
  refine ⟨-s,neg_ne_zero.mpr hs.ne',by linarith,?_⟩
  simpa [linear,act,mul_assoc] using mul_pos hs hu

end Raw
end Chambers.Offset
