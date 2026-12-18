import SkiesMiddleBridge261

/-! Direct affine transfer from the node chart to either
oblique saddle chart without a time rescaling. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median.Pole
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (p : Pole w)
def H := -(w.D*p.z+w.f 2)/p.l
def J := w.D+2*w.k*p.H
def g := -p.σ*(w.k*p.H^2+w.D*p.H+w.f 0-p.z)
def raw : Offset.Raw :=
  ⟨p.tilt,p.σ*(2*w.k*p.tilt-w.k-1),w.k*(w.k*p.tilt-1),p.H-2*p.tilt*p.J,
    p.σ*(w.k*p.H+p.J-2*p.tilt*w.k*p.J),p.l-p.σ*w.k*p.g-p.H*p.J+p.tilt*p.J^2,p.g⟩
def M : Matrix2 := ((w.k,-p.σ),(p.j,p.σ*p.z))
def off : Plane := (w.k*p.H+w.D,p.σ*p.H)
def map (x : Plane) := act p.M x+p.off
def pull (x : Plane) := x.1-p.z*x.2

theorem view (x : Plane) : p.map x=(w.k*(p.pull x+p.H)+w.D+p.l*x.2, -p.σ*(p.pull x-p.H)) := by
  ext <;> simp [map,M,act,off,pull,l] <;> ring
theorem ascent (x : Plane) : (p.map x).1+w.k*p.σ*(p.map x).2-p.J=p.l*x.2 := by
  rw [p.view];unfold J;dsimp
  linear_combination -w.k*(p.pull x-p.H)*p.σsq
theorem ground (x : Plane) : p.H-p.σ*(p.map x).2=p.pull x := by
  rw [p.view];dsimp
  linear_combination (p.pull x-p.H)*p.σsq
theorem speed (x : Plane) :
    vel p.raw.make x=(p.tilt*(x.1+w.k*p.σ*x.2-p.J)^2+(p.H-p.σ*x.2)*(x.1+w.k*p.σ*x.2-p.J)
      +p.l-p.σ*w.k*(x.1*x.2+p.g),x.1*x.2+p.g) := by
  change vel (rect _ _ _ _ _ _ _) _=_
  rw [rect_vel]
  unfold raw
  rcases p.hs with hs|hs <;> dsimp <;> rw [hs] <;> congr 1 <;> ring

variable (h : w.Roots)
include h
theorem direct : 0<determinant p.M := by
  have he := p.large h
  unfold l at he
  unfold M determinant wedge;dsimp;linarith only [he]
theorem signB : p.σ*p.raw.B<0 := by
  change p.σ*(p.σ*_)<0
  rw [←mul_assoc,←pow_two,p.σsq,one_mul];linarith only [h.k,p.short h]
theorem signC : p.raw.C<0 := mul_neg_of_pos_of_neg h.posK (sub_neg.mpr (p.short h))
theorem normal (x : Plane) :
    (p.map x).1*(p.map x).2+p.g= -p.σ*p.pull (vel w.f x) := by
  have ha : p.H*p.l= -(w.D*p.z+w.f 2) := div_mul_cancel₀ _ (p.nonzero h)
  have hi : vel w.f x=(w.k*x.1^2+w.m*x.1*x.2-area w*x.2^2+w.D*x.1+w.f 2*x.2+w.f 0,x.1*x.2+1) := by
    rw [←field_eval,h.spec]
    ext <;> simp [Data.profileC,FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval,area_eq h] <;> ring
  rw [hi,p.view]
  unfold g pull;dsimp
  have hh := p.prod
  unfold l j at *
  linear_combination p.σ*x.2*ha+p.σ*x.2^2*hh
theorem velocity (x : Plane) : vel p.raw.make (p.map x)=act p.M (vel w.f x) := by
  rw [p.speed,p.ascent,p.ground,p.normal h]
  unfold act M pull
  dsimp
  rw [h.transverse]
  refine Prod.ext ?_ ?_
  · have ht := p.t_eq h
    unfold l at *
    linear_combination (w.k*p.z+p.j)*x.2^2*ht+w.k*((vel w.f x).1-p.z*(x.1*x.2+1))*p.σsq
  ring
theorem frame : Pushes p.M p.off w.f p.raw.make := Binest.push_vel (p.direct h).ne' (p.velocity h)
end Chambers.Skies.Median.Pole