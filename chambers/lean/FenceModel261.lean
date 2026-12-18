import OffsetRaw261
import SingleVacancy261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Chambers.Single (X Y west east)
open Chambers.Offset (Raw)

structure Data where
  p : Raw
  b : ℝ
  l : ℝ
  c : ℝ

namespace Data
variable (r : Data)
def D := r.p.B+(r.p.q-1)*r.b
def A := r.p.C+r.D*r.b
def B := r.p.e+r.D*r.l+(r.p.d+r.p.q*r.l)*r.b
def C := r.p.j-r.b*r.p.g+r.p.d*r.l+r.p.q*r.l^2-(2*r.p.q*r.b+r.p.B)*r.c
def form (y w : ℝ) := r.A*y^2+r.B*y*w+r.C*w^2
def drift := r.p.g-(1+r.p.q)*r.c

structure Ready : Prop where
  lo : 0 < r.p.q
  hi : r.p.q < 1
  offset : 0 < r.p.g
  cpos : 0 < r.c
  drift : 0 < r.drift
  tune : r.p.d+(1+2*r.p.q)*r.l=0
  quad : ∀ y w : ℝ, y ≠ 0 → r.form y w < 0
  pole : ∀ x y : ℝ, 0 < y → x ≤ r.b*y → ang r.p.make (x,y) ≠ 0

def rail (m : Plane) (z : Space) := X m z-r.b*Y m z-r.l*z.2
def V (m : Plane) (z : Space) := r.rail m z * Y m z + r.c*z.2^2
def factor (g : Coeff) (m : Plane) (z : Space) :=
  (1+r.p.q)*X m z+r.D*Y m z+(r.p.d+r.p.q*r.l)*z.2-2*radial g z

theorem rail_cont (m : Plane) : Continuous (r.rail m) := by unfold rail X Y; fun_prop
theorem V_cont (m : Plane) : Continuous (r.V m) := by unfold V rail X Y; fun_prop
theorem factor_cont (g : Coeff) (m : Plane) : Continuous (r.factor g m) := by
  unfold factor X Y radial hom; fun_prop

end Data
open Data
variable {r : Data} {m : Plane} {f : Coeff} {z : ℝ → Space} {u : Space}

structure View (r : Data) (m : Plane) (f : Coeff) : Prop extends r.Ready where
  push : Pushes Id2 (-m) r.p.make f

namespace View
variable (h : View r m f)
include h

theorem flow (u : Space) : hom f u.1 u.2 = hom r.p.make (X m u,Y m u) u.2 := by
  have he := h.push.action (u.1+u.2 • m,u.2)
  simp only [ext_apply,pairH,act_id,smul_neg,add_neg_cancel_right] at he
  rw [he]
  have hz : u.1 + u.2 • m = (X m u,Y m u) := by ext <;> simp [X,Y,mul_comm]
  rw [hz]

theorem high (v : Plane) : hom f v 0 = hom r.p.make v 0 := by simpa [act_id] using h.push.boundary v
theorem angle (v : Plane) : ang f v = ang r.p.make v := by unfold ang; rw [h.high]

theorem rate (hz : Trajectory f z) (t : ℝ) :
    HasDerivAt (Y m ∘ z) ((X m (z t)-radial f (z t))*Y m (z t)+r.p.g*(z t).2^2) t := by
  have he := (hz.Y t).add ((hz.W t).const_mul m.2)
  refine he.congr_deriv ?_
  change (hom f (z t).1 (z t).2).2-radial f (z t)*(z t).1.2 + m.2*(-radial f (z t)*(z t).2) = _
  rw [h.flow]
  simp [Offset.Raw.make,hom,Y]
  ring

theorem upper (hz : Trajectory f z) (hw : 0 < (z 0).2) (hy : 0 < Y m (z 0)) (t : ℝ) (ht : 0 ≤ t) :
    0 < Y m (z t) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact hy
  apply FourCycles.Excursion.upcross (f:=Y m ∘ z) ht (fun u _ => (h.rate hz u).differentiableAt) _ hy.le
  intro s _ he
  change Y m (z s) = 0 at he
  rw [(h.rate hz s).deriv,he,mul_zero,zero_add]
  exact mul_pos h.offset (sq_pos_of_pos (hz.height_pos hw _))

theorem xrate (hz : Trajectory f z) (t : ℝ) :
    HasDerivAt (X m ∘ z) ((hom r.p.make (X m (z t),Y m (z t)) (z t).2).1 -
      radial f (z t)*X m (z t)) t := by
  have he := (hz.X t).add ((hz.W t).const_mul m.1)
  refine he.congr_deriv ?_
  change (hom f (z t).1 (z t).2).1 - radial f (z t)*(z t).1.1 +
    m.1*(-radial f (z t)*(z t).2) = _
  rw [h.flow]
  unfold X; ring

set_option maxHeartbeats 500000 in
theorem wall (hz : Trajectory f z) (t : ℝ) : HasDerivAt (r.V m ∘ z)
    (r.factor f m (z t)*r.V m (z t) + r.form (Y m (z t)) (z t).2*Y m (z t) +
      r.drift*(z t).2^2*r.rail m (z t)) t := by
  have hy := h.rate hz t
  have hx := h.xrate hz t
  have hw := hz.W t
  have ht := (((hx.sub (hy.const_mul r.b)).sub (hw.const_mul r.l)).mul hy).add ((hw.pow 2).const_mul r.c)
  refine ht.congr_deriv ?_
  simp only [comp_apply,Pi.sub_apply]
  simp [Data.B,Data.A,Data.C,Data.D,Data.factor,Data.V,Data.rail,Data.form,Data.drift,
    Offset.Raw.make,hom,compact]
  linear_combination -r.c*(z t).2^3*h.tune

end View
end Chambers.Fence
