import BautinForm261

/-! Other equilibria of a canonical Bautin field. None can
be a focus in the five bands with positive T. -/
open Set
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
variable {a p : Plane}

def plant (p : Plane) : Plane :=
  let x := p.1
  let y := p.2
  (y*(9*x^2*y-3*x^2+y^3+y^2)/(x^2+y^2)^2,-x*(5*x^2*y-x^2-3*y^3+3*y^2)/(x^2+y^2)^2)

theorem planted (hz : vel (F a) p=0) (hn : p≠0) : a=plant p := by
  have hh := sq_pos hn
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  change 0<p.1^2+p.2^2 at hh
  simp [vel,hom,F] at hx hy
  ext <;> dsimp [plant] <;> rw [eq_div_iff (pow_ne_zero _ hh.ne')]
  · linear_combination (p.1^2-p.2^2)*hx-2*p.1*p.2*hy
  linear_combination 2*p.1*p.2*hx+(p.1^2-p.2^2)*hy

theorem tr_eq (a p : Plane) : tr (F a) p=5*p.1 := by simp [tr,F];ring

theorem planted_det (hz : vel (F a) p=0) (hn : p≠0) : det (F a) p=3*(p.2-1) := by
  have hh := sq_pos hn
  change 0<p.1^2+p.2^2 at hh
  rw [planted hz hn]
  simp [F,det,plant]
  generalize hx : p.1^2+p.2^2=x at hh ⊢
  field_simp
  rw [←hx];ring

theorem planted_T (hz : vel (F a) p=0) (hn : p≠0) :
    BautinBands.T a.1 a.2 * Affine.sq p = 2*p.1^2-p.2+1 := by
  have hh := sq_pos hn
  change 0<p.1^2+p.2^2 at hh
  rw [planted hz hn]
  simp [BautinBands.T,Affine.sq,plant]
  generalize hx : p.1^2+p.2^2=x at hh ⊢
  field_simp
  rw [←hx];ring

theorem unique_focus (h : 0 < BautinBands.T a.1 a.2) (hp : p ∈ (field (F a)).good) : p=0 := by
  by_contra hn
  have ht := hp.2
  have hz : vel (F a) p=0 := (field_eval _ _).symm.trans hp.1
  rw [field_trace,field_det,tr_eq,planted_det hz hn] at ht
  have hh := mul_pos h (sq_pos hn)
  rw [planted_T hz hn] at hh
  nlinarith only [ht,hh,sq_nonneg p.1]

end Chambers.Bautin
