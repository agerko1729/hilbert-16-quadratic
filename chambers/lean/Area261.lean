import Rates261
import Orbital261

/-! Normal variational equation in the hemisphere. The scalar coordinate
is the oriented area of the velocity and the variational vector. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers
namespace Return
open Lyap

def divS (f : Coeff) (z : Space) : ℝ :=
  (homD f z e₁).1 + (homD f z e₂).2 - 4*radial f z

def area (f : Coeff) (z v : Space) : ℝ := vol z (compact f z) v

theorem divS_affine (f : Coeff) {z : Space} (hw : z.2 ≠ 0) :
    divS f z = z.2 * tr f (affine z) - 4 * radial f z := by
  simp [divS,homD,e₁,e₂,tr,affine]
  field_simp

theorem smooth_divS (f : Coeff) : Continuous (divS f) := by
  unfold divS homD radial hom
  fun_prop

theorem unit_dot {z : Space} (h : z ∈ disk) : dot z z = 1 := by
  unfold dot
  simpa only [pow_two] using h.1

theorem area_flow (f : Coeff) (z : Space) : area f z (compact f z) = 0 := by
  simp only [area,vol,dot,cross]
  ring

theorem area_add (f : Coeff) (z u v : Space) : area f z (u + v) = area f z u + area f z v := by
  simp [area,vol,dot,cross]
  ring

theorem area_smul (f : Coeff) (z u : Space) (t : ℝ) :
    area f z (t • u) = t * area f z u := by
  simp [area,vol,dot,cross]
  ring

theorem area_cross (f : Coeff) {z : Space} (hz : z ∈ disk) :
    area f z (cross z (compact f z)) = dot (compact f z) (compact f z) := by
  have h (u : Space) : vol z u (cross z u) = dot z z*dot u u-(dot z u)^2 := by
    simp only [vol,dot,cross]
    ring
  simp [area,h,unit_dot hz,tangent_compact f z hz]

theorem frame (z u v : Space) :
    (dot z z * dot u u - (dot z u)^2) • v =
      vol z u v • cross z u +
      (dot u u * dot z v - dot z u * dot u v) • z +
      (dot z z * dot u v - dot z u * dot z v) • u := by
  ext <;> simp [dot,vol,cross] <;> ring

theorem area_kernel (f : Coeff) {z v : Space} (hz : z ∈ disk) (hv : dot z v = 0)
    (hm : compact f z ≠ 0) (ha : area f z v = 0) :
    v = (dot (compact f z) v / dot (compact f z) (compact f z)) • compact f z := by
  have he := frame z (compact f z) v
  unfold area at ha
  simp [unit_dot hz,hv,tangent_compact f z hz,ha] at he
  have hd := (dot_pos hm).ne'
  rw [div_eq_mul_inv, mul_comm, mul_smul, ← he, smul_smul,inv_mul_cancel₀ hd,one_smul]

theorem cross_rate {x y : ℝ → Space} {p q : Space} {s : ℝ}
    (hx : HasDerivAt x p s) (hy : HasDerivAt y q s) :
    HasDerivAt (fun t => cross (x t) (y t)) (cross p (y s) + cross (x s) q) s := by
  have a := ((Yrate hx).mul (Wrate hy)).sub ((Wrate hx).mul (Yrate hy))
  have b := ((Wrate hx).mul (Xrate hy)).sub ((Xrate hx).mul (Wrate hy))
  have c := ((Xrate hx).mul (Yrate hy)).sub ((Yrate hx).mul (Xrate hy))
  convert! (a.prodMk b).prodMk c using 1
  ext <;> simp [cross] <;> ring

set_option maxHeartbeats 1500000 in
theorem area_derivative_identity (f : Coeff) (z v : Space) :
    vol z (compactD f z (compact f z)) v + vol z (compact f z) (compactD f z v) =
      divS f z * area f z v := by
  let w := compact f z
  have transv (u : Space) :
      vol (homD f z z,0) u v + vol z (homD f z u,0) v + vol z u (homD f z v,0) =
        ((homD f z e₁).1 + (homD f z e₂).2) * vol z u v := by
    simp [e₁,e₂,vol,dot,cross,homD]
    ring
  have h₁ : vol (homD f z z,0) w v = 2*radial f z * vol z w v := by
    rw [euler_homD]
    simp [w,compact,vol,dot,cross]
    ring
  have h₂ : vol z (compactD f z w) v + vol z w (compactD f z v) =
      vol z (homD f z w,0) v + vol z w (homD f z v,0) - 2*radial f z * vol z w v := by
    simp [compactD,vol,dot,cross]
    ring
  change vol z (compactD f z w) v + vol z w (compactD f z v) = divS f z * vol z w v
  rw [h₂,divS]
  linarith only [h₁,transv w]

theorem area_rate {f : Coeff} {z v : ℝ → Space} {q : Space} {t : ℝ}
    (hz : HasDerivAt z (compact f (z t)) t) (hv : HasDerivAt v q t) :
    HasDerivAt (fun s => area f (z s) (v s))
      (divS f (z t) * area f (z t) (v t) +
       area f (z t) (q - compactD f (z t) (v t))) t := by
  have hh := dot_rate hz (cross_rate (compact_rate f hz) hv)
  convert! hh using 1
  rw [← area_derivative_identity]
  simp [area,vol,dot,cross]
  ring

theorem normal_rate {f : Coeff} {z v : ℝ → Space} {t : ℝ}
    (hz : HasDerivAt z (compact f (z t)) t)
    (hv : HasDerivAt v (fderiv ℝ (compact f) (z t) (v t)) t) :
    HasDerivAt (fun s => area f (z s) (v s)) (divS f (z t) * area f (z t) (v t)) t := by
  have he := area_rate hz hv
  rw [derivative_compact,sub_self] at he
  have h₀ : area f (z t) 0 = 0 := by simp [area,vol,dot,cross]
  simpa only [h₀,add_zero] using he

end Return
end Chambers
