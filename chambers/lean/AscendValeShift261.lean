import AscendValeRates261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Shelf (grade red)
open ChamberWeakBound (X)
variable {d : Base}

def forward (d : Base) (z : Patch) (s : ℝ) : Patch :=
  let u := form z
  (z.1, u.A+s*d.1,u.e+s*d.2.1,
    u.j-s*((2*u.C*u.A+u.e)*d.1+u.A*d.2.1+s*d.1*(u.C*d.1+d.2.1)))

@[simp] theorem start (d : Base) (z : Patch) : forward d z 0=z := by simp [forward,form]

theorem forward_reg (d : Base) (z : Patch × ℝ) :
    AnalyticAt ℝ (fun u : Patch × ℝ => forward d u.1 u.2) z := by
  apply ContDiffAt.analyticAt
  simp only [forward,form];fun_prop

def move (p : Params) (d : Base) (s : ℝ) := form (forward d (code p) s)
@[simp] theorem stay (p : Params) (d : Base) : move p d 0=p := by simp [move]

theorem tether (d : Base) (p : Params) (s : ℝ) :
    let u := move p d s
    u.j-ceiling u u.A u.e=p.j-ceiling p p.A p.e := by
  simp only [move,forward,code,base,form,ceiling,Params.t];ring

def Tangent (p : Params) (d : Base) := d.2.2= -(2*p.C*p.A+p.e)*d.1-p.A*d.2.1
theorem tangent (h : Mark p) (i : ℝ) : Tangent p (wind p i) := by
  unfold Tangent wind
  rw [rate_eq h];ring
theorem Tangent.neg (h : Tangent p d) : Tangent p (-d) := by
  unfold Tangent at *
  simp only [Prod.fst_neg,Prod.snd_neg,h];ring

theorem travel_A (p : Params) (d : Base) : HasDerivAt (fun s => (move p d s).A) d.1 0 := by
  apply (((hasDerivAt_id' 0).mul_const d.1).const_add p.A).congr_deriv
  ring
theorem travel_E (p : Params) (d : Base) : HasDerivAt (fun s => (move p d s).e) d.2.1 0 := by
  apply (((hasDerivAt_id' 0).mul_const d.2.1).const_add p.e).congr_deriv
  ring
theorem travel (h : Tangent p d) : HasDerivAt (fun s => base (move p d s)) d 0 := by
  have he := hasDerivAt_id' (0:ℝ)
  have hj : HasDerivAt (fun s => (move p d s).j) d.2.2 0 := by
    apply ((he.fun_mul (((he.mul_const d.1).mul_const (p.C*d.1+d.2.1)).const_add
      ((2*p.C*p.A+p.e)*d.1+p.A*d.2.1))).const_sub p.j).congr_deriv
    rw [h];ring
  exact (travel_A p d).prodMk ((travel_E p d).prodMk hj)

theorem reverse (p : Params) (d : Base) (s : ℝ) : move p (-d) s=move p d (-s) := by
  unfold move
  congr 1
  ext <;> simp [forward];ring

end Chambers.Ascend.Basin.Vale
