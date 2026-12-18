import ShiftMarks261
import TestFirst261

/-! The modal coefficients are translation invariant. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine
open FourCycles.Focus.General (mode frame original poly back K R)
open FourCycles.Confinement (freq)
variable {a : Pair} {e : ℝ} {f g : Coeff} {p u : Plane}

theorem moved_mode (h : Pushes Id2 u f g) :
    mode (field g) (p+u) = mode (field f) p := by
  have he : Unfold.same g f := by
    intro v; simpa only [act_id,comp_id,id_comp] using h.boundary v
  have ha : jac g (p+u)=jac f p := by simpa only [act_id,comp_id,id_comp] using h.derivative p
  have hp : det g (p+u)=det f p := by simpa only [act_id,comp_id,id_comp] using (h.eigenvalues p).2
  obtain ⟨a,b,c,d,e,j⟩ := Node.Elliptic.same_lead he
  have hh : original (field g)=original (field f) := by simp [original,field,a,b,c,d,e,j]
  have hx : (field g).X.dx (p+u)=(field f).X.dx p := by
    have hh := congrArg (fun z : Matrix2 => z.1.1) ha
    unfold field FourCycles.Poly.dx
    unfold jac at hh
    linarith only [hh]
  have hy : (field g).Y.dx (p+u)=(field f).Y.dx p := by
    have hh := congrArg (fun z : Matrix2 => z.1.2) ha
    unfold field FourCycles.Poly.dx
    unfold jac at hh
    linarith only [hh]
  have hz : K (field g) (p+u)=K (field f) p := by rw [K,K,hy,freq,freq,field_det,field_det,hp]
  have hr : R (field g) (p+u)=R (field f) p := by rw [R,R,hx,hy]
  simp only [mode,poly,FourCycles.Focus.General.frame,back,hh,hz,hr]

theorem first_at : Hopf.first (a.atMark 1 e) 0 = Hopf.first (a.form e) (1,0) := by
  have hp : Pushes Id2 (-1,0) (a.form e) (a.atMark 1 e) := a.frame (i:=1) (by norm_num) e
  have hm := moved_mode (p:=(1,0)) hp
  rw [show ((1,0):Plane)+(-1,0)=0 by ext <;> simp] at hm
  simp only [Hopf.first,hm]
end Chambers.Twin.Pair