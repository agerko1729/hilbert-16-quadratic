import SctRange261
import SctDampClean261

/-! Transfer between rectangular and oblique return sections. -/
open Set
noncomputable section
namespace Chambers.Sct
open FourCycles (DoubleParams Params)
open Chambers.Affine
open Perturb (coefficients)
open Tests (Robust Clean)
variable {m : Plane} {c : RChart} {p : Params}

def matrix (w : FourCycles.Perko.Mat) : Matrix2 := ((w.a,w.c),(w.b,w.d))
theorem mat (w : FourCycles.Perko.Mat) (x : Plane) : act (matrix w) x=w.apply x := rfl
theorem det_matrix (w : FourCycles.Perko.Mat) : determinant (matrix w)=w.det := by
  dsimp [matrix,determinant,FourCycles.Perko.Mat.det,wedge];ring

def Stable (F : FourCycles.Field) (m : Plane) :=
  Robust (coefficients F) m → Clean F m

namespace Stable
variable {F H : FourCycles.Field} {A : Matrix2} {u : Plane} {r : ℝ}
theorem pull (hp : Pushes A u (coefficients F) (coefficients H))
    (h : Stable H (act A m+u)) : Stable F m := by
  intro hr
  have hh := h (hr.push hp)
  have he : Clean (field (coefficients H)) (act A m+u) := hh
  exact Clean.unpush hp he

theorem pullScale (hr : r≠0) (hp : Pushes A u (r • coefficients F) (coefficients H))
    (h : Stable H (act A m+u)) : Stable F m := by
  intro ha
  have hh := h ((ha.scale hr).push hp)
  have he : Clean (field (coefficients H)) (act A m+u) := hh
  exact Clean.unscale hr (Clean.unpush hp he)

theorem both (w : c.BothRoots) (h : Stable w.params.field (w.change.map m)) : Stable c.field m := by
  have hp := Tests.Both.push (p:=raw c) w
  rw [coeff] at hp
  exact pullScale w.change.nz hp h

theorem roots (w : c.Roots) (h : Stable w.params.field (w.change.map m)) : Stable c.field m := by
  have hp : Pushes (matrix w.matrix) 0 (w.change.scale • coefficients c.field)
      (coefficients w.params.field) := by
    apply Binest.push_vel (by rw [det_matrix];exact w.det_nz)
    intro z
    rw [add_zero,←field_eval,Perturb.field_coefficients,vel,smul_hom,act_scale]
    change w.params.field.eval (w.matrix.apply z)=w.change.scale • w.matrix.apply (vel (coefficients c.field) z)
    rw [←field_eval,Perturb.field_coefficients];exact w.velocity z
  exact pullScale w.change.nz hp h

theorem oblique (d : FourCycles.Definite.Direction p) (h : Stable d.v.field (d.change.map m)) :
    Stable p.field m := by
  let M := FourCycles.Oblique.matrix p d.r
  have hd : determinant (matrix M)≠0 := by
    rw [det_matrix,show M.det=|FourCycles.Oblique.c p d.r| from FourCycles.Oblique.matrix_det p d.r]
    exact abs_ne_zero.mpr d.det.ne'
  have hp : Pushes (matrix M) (FourCycles.Oblique.shift p d.r) (coefficients p.field)
      (coefficients d.v.field) := by
    apply Binest.push_vel hd
    intro z
    rw [mat,mat,←field_eval,←field_eval,Perturb.field_coefficients,Perturb.field_coefficients]
    rw [FourCycles.Oblique.matrix_chart,FourCycles.Oblique.matrix_lin]
    exact FourCycles.Oblique.raw_velocity p d.r d.root d.det.ne' z
  exact pull hp h

end Stable
end Chambers.Sct
