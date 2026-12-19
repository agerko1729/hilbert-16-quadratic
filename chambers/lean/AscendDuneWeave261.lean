import AscendDuneWave261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open Function
open Binest (Circle)
variable {u : Site} {z : Plane} {K : Set Plane} {P Q : ℝ}

def density (P Q : ℝ) (z : Plane) := Real.exp (-P*Real.log z.1-Q*Real.log z.2)
def rho (u : Site) (P Q : ℝ) (z : Plane) := density P Q z • vel u.emit z
def div (u : Site) (P Q : ℝ) (z : Plane) :=
  tr u.emit z-P*(z.1+u.M*z.2+u.e+u.a/z.1)-Q*(u.N*z.1+z.2+u.l+u.b/z.2)

theorem smooth_rho (h : east z) : ContDiffAt ℝ 1 (rho u P Q) z := by
  unfold rho density vel hom
  fun_prop (disch:=first | exact h.1.ne' | exact h.2.ne)

theorem rho_D (h : east z) (v : Plane) :
    fderiv ℝ (rho u P Q) z v = density P Q z • act (jac u.emit z) v +
      (density P Q z * (-P*(v.1/z.1)-Q*(v.2/z.2))) • vel u.emit z := by
  let a := Flux.ray z v
  have hp : a 0=z := by simp [a,Flux.ray]
  have hz : HasDerivAt a v 0 := Flux.ray_deriv _ _ _
  have hv := Binest.vel_rate u.emit hz
  have hx : HasDerivAt (fun t=>(a t).1) v.1 0 := hz.fst
  have hy : HasDerivAt (fun t=>(a t).2) v.2 0 := hz.snd
  have hw : HasDerivAt (density P Q ∘ a) (density P Q z * (-P*(v.1/z.1)-Q*(v.2/z.2))) 0 := by
    have hx' := (hx.log (by rw [hp];exact h.1.ne')).const_mul (-P)
    have hy' := (hy.log (by rw [hp];exact h.2.ne)).const_mul Q
    convert! (hx'.sub hy').exp using 1
    simp only [hp,density,Pi.sub_apply]
  have hd := ((smooth_rho (u:=u) (P:=P) (Q:=Q) (hp.symm ▸ h)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (hd.comp_hasDerivAt 0 hz).unique (hw.smul hv)
  simpa only [comp_apply,hp] using he

theorem tr_emit (u : Site) (z : Plane) : tr u.emit z=(2+u.N)*z.1+(2+u.M)*z.2+u.e+u.l := by
  simp [tr,Site.emit];ring

theorem weighted (h : east z) : Flux.div (rho u P Q) z = density P Q z * div u P Q z := by
  rw [Flux.div,Flux.trace,rho_D h,rho_D h,Site.eval,Site.jacobian,div,tr_emit]
  have hx := h.1.ne'
  have hy := h.2.ne
  simp [act];field_simp;ring

theorem at_zero (hz : vel u.emit z=0) (hx : z.1≠0) (hy : z.2≠0) :
    div u P Q z=tr u.emit z := by
  have he := congrArg Prod.fst hz
  have hf := congrArg Prod.snd hz
  simp only [Site.eval,Prod.fst_zero,Prod.snd_zero] at he hf
  unfold div;field_simp
  linear_combination -P*z.2*he-Q*z.1*hf

theorem Canvas.needed (h : Canvas u) (hm : east m) (hc : Circle u.emit m K) (P Q : ℝ) :
    ∃ z,east z ∧ div u P Q z≤0 := by
  by_contra! hn
  apply h.forbidden hm hc (G:=rho u P Q) (fun _ h=>smooth_rho h)
  · intro x hx;rw [weighted hx];exact mul_pos (Real.exp_pos _) (hn _ hx)
  intro z _;simp [rho,wedge];ring
end Chambers.Ascend.Dune
