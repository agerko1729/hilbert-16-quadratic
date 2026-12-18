import BautinParams261
import BautinOrient261

/-! The opposite-root chart, including the possible reversal of
time and abscissa. -/
open Set
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
variable {q c u n : ℝ}

theorem Horizontal.opp (h : Horizontal u n) : Range (u/(1+u)) (n/(1+u)) := by
  have hj : 0<1+u := by linarith [h.lower]
  have h₁ : 1+2*(u/(1+u))=(1+3*u)/(1+u) := by field_simp;ring
  have h₂ : 1-3*(u/(1+u))=(1-2*u)/(1+u) := by field_simp;ring
  have he : (1-u/(1+u))*(1+2*(u/(1+u)))^2-5*(n/(1+u))^2*(u/(1+u)+3) =
      ((1+3*u)^2-5*n^2*(3+4*u))/(1+u)^3 := by field_simp;ring
  exact ⟨(div_lt_one hj).mpr (by linarith), h₁.symm ▸ div_pos h.lower hj,div_ne_zero h.index hj.ne',
    h₂.symm ▸ div_ne_zero h.corner hj.ne',div_ne_zero h.damping hj.ne',
    he.symm ▸ div_ne_zero h.strength (pow_ne_zero _ hj.ne')⟩

def model (p : FourCycles.Params) : Coeff := ![p.j,1-p.A,p.e,p.q,1,p.C,p.A/(1+2*p.q),0,0,0,1,0]
def A (q : ℝ) := (4-2*q)/(1+2*q)
def scale (q c : ℝ) := -1/(c*(1+2*q))
def basis (q c : ℝ) : Matrix2 :=
  ((scale q c/(1-q),0),(scale q c*c/(1-q),-A q/(1-q)))
def shift (q c : ℝ) : Plane := (scale q c*c,A q)

theorem Range.nz (h : Range q c) : scale q c ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero h.damping h.lower.ne')

set_option maxHeartbeats 1200000 in
theorem Range.push (h : Range q c) : Pushes (basis q c) (shift q c)
    (scale q c • horizontal (q/(1-q)) (c/(1-q))) (model (opposite q c)) := by
  have h₀ := sub_pos.mpr h.upper
  have h₁ := h.lower
  have h₂ : 0<4-2*q := by linarith [h.upper]
  have hc := h.damping
  have hA : A q ≠ 0 := (div_pos h₂ h₁).ne'
  constructor
  · simp [determinant,basis,wedge,hA,h₀.ne',h.nz]
  rintro ⟨⟨x,y⟩,w⟩
  rw [ext_apply]
  simp only [pairH,smul_hom]
  ext <;> simp [act,basis,shift,scale,A,model,opposite,horizontal,hom]
  all_goals
    generalize hz : 1+2*q=z at h₁ ⊢
    generalize hv : 4-2*q=v at h₂ ⊢
    field_simp
    first | rw [←hz,←hv]; ring | ring

theorem Horizontal.push (h : Horizontal u n) :
    let q := u/(1+u)
    let c := n/(1+u)
    Pushes (basis q c) (shift q c) (scale q c • horizontal u n) (model (opposite q c)) := by
  have hj : 0<1+u := by linarith [h.lower]
  have he : 1-u/(1+u)=1/(1+u) := by field_simp;ring
  have hs (k : ℝ) : k/(1+u)/(1-u/(1+u))=k := by rw [he];field_simp
  have hp := h.opp.push
  rw [hs,hs] at hp
  exact hp

end Chambers.Bautin
