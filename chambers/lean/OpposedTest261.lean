import OneStrongClean261

/-! The opposite-trace condition and the nest bound survive any
    nonsingular affine change and any nonzero scaling. -/
open Set
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open FourCycles (Field Conjugacy)
variable {F H : Field} {f g : Coeff} {m : Plane} {M : Matrix2} {u : Plane} {r : ℝ}

def Opposed (f : Coeff) (m : Plane) :=
  ∀ n, vel f n=0 → n≠m → tr f n*tr f m<0

theorem Opposed.push (h : Opposed f m) (b : Pushes M u f g) : Opposed g (act M m+u) := by
  intro p he hn
  obtain ⟨n,rfl⟩ := Wheel.surj_frame b p
  rw [b.forward] at he
  have hv : vel f n=0 := by rw [←inv_act M (vel f n) b.nonsingular,he,act_zero]
  rw [(b.eigenvalues _).1,(b.eigenvalues _).1]
  exact h n hv (fun e => hn (by rw [e]))

theorem Opposed.scale (h : Opposed f m) (hr : r≠0) : Opposed (r • f) m := by
  intro n he hn
  rw [vel,smul_hom,smul_eq_zero] at he
  rw [smul_tr,smul_tr,mul_mul_mul_comm,←pow_two]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hr) (h n (he.resolve_left hr) hn)

def Narrow (F : Field) (m : Plane) := (F.nest m).Subsingleton

theorem Narrow.pull (b : Conjugacy F H) (h : Narrow H (b.map m)) : Narrow F m := by
  unfold Narrow at *
  rw [←encard_le_one_iff_subsingleton,b.nest_count,encard_le_one_iff_subsingleton]
  exact h

theorem Narrow.unpush (b : Pushes M u f g) (h : Narrow (field g) (act M m+u)) :
    Narrow (field f) m := Narrow.pull b.conjugacy h

theorem Narrow.unscale (hr : r≠0) (h : Narrow (field (r • f)) m) : Narrow (field f) m :=
  Narrow.pull (clockChange f r hr) h

end Chambers.Tests
