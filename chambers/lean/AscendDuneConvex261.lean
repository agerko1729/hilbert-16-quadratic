import AscendDuneWeave261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


open Binest (Circle)
variable {u : Site} {z : Plane} {K : Set Plane}
def α (u : Site) (m : Plane) := u.a/m.1^2
def β (u : Site) (m : Plane) := u.b/m.2^2
def D (u : Site) (m : Plane) := u.M*u.N-(1-α u m)*(1-β u m)

theorem Canvas.needed_up (h : Canvas u) (hm : east m) (hc : Circle u.emit m K) (P Q : ℝ) :
    ∃ z,east z ∧ 0≤div u P Q z := by
  by_contra! hn
  apply h.forbidden hm hc (G:= -(rho u P Q)) (fun _ h=>(smooth_rho h).neg)
  · intro x hx
    have he : Flux.div (-rho u P Q) x= -Flux.div (rho u P Q) x := by
      simp [Flux.div,Flux.trace,fderiv_neg];ring
    rw [he,weighted hx];exact neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) (hn _ hx))
  intro z _;simp [rho,wedge];ring

theorem stationary (h : east m) (he : vel u.emit m=0) :
    u.e= -m.1-u.M*m.2-u.a/m.1 ∧ u.l= -u.N*m.1-m.2-u.b/m.2 := by
  have a := congrArg Prod.fst he
  have b := congrArg Prod.snd he
  simp only [Site.eval,Prod.fst_zero,Prod.snd_zero] at a b
  constructor <;> field_simp [h.1.ne',h.2.ne] <;> linarith only [a,b]

theorem area_pos (h : east m) (he : vel u.emit m=0) (hp : 0<det u.emit m) : 0<D u m := by
  obtain ⟨h₁,h₂⟩ := stationary h he
  have hv : det u.emit m= -(m.1*m.2)*D u m := by
    rw [←determinant_jac,Site.jacobian]
    simp only [Affine.determinant,wedge,h₁,h₂,D,α,β]
    field_simp [h.1.ne',h.2.ne];ring
  rw [hv] at hp
  exact pos_of_mul_pos_right hp (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h.1.le h.2.le))

theorem formula (hm : east m) (hz : east z) (P Q : ℝ) :
    div u P Q z=div u P Q m+
      (2+u.N-P*(1-α u m)-Q*u.N)*(z.1-m.1)+
      (2+u.M-P*u.M-Q*(1-β u m))*(z.2-m.2)-
      P*α u m*(z.1-m.1)^2/z.1-Q*β u m*(z.2-m.2)^2/z.2 := by
  rw [div,div,tr_emit,tr_emit]
  unfold α β
  field_simp [hm.1.ne',hm.2.ne,hz.1.ne',hz.2.ne];ring

theorem Canvas.bend (h : Canvas u) (hm : east m) (ho : Circle u.emit m K) (hv : 0<det u.emit m)
    (ha : 0≤u.a) (hb : u.b≤0) (ht : tr u.emit m<0)
    (hg : (u.N+2)*(-u.b)<(u.N+u.N*u.M-2)*m.2^2) : False := by
  have he := area_pos hm ho.zero hv
  let P := (u.N*(2+u.M)-(2+u.N)*(1-β u m))/D u m
  let Q := (u.M*(2+u.N)-(2+u.M)*(1-α u m))/D u m
  have hd : 0≤α u m := div_nonneg ha (sq_nonneg _)
  have hk : β u m≤0 := div_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)
  have hP : 0<P := by
    apply div_pos _ he
    unfold β
    have hx := sq_pos_of_ne_zero hm.2.ne
    rw [show u.N*(2+u.M)-(2+u.N)*(1-u.b/m.2^2)=((u.N+u.N*u.M-2)*m.2^2-(u.N+2)*(-u.b))/m.2^2 by field_simp [hm.2.ne];ring]
    exact div_pos (sub_pos.mpr hg) hx
  have hQ : 0<Q := by
    apply div_pos _ he
    linarith only [mul_nonneg (show 0≤2+u.M by linarith only [h.hor]) hd,h.hor,h.ver,
      mul_pos (sub_pos.mpr h.hor) (sub_pos.mpr h.ver)]
  have h₁ : 2+u.N-P*(1-α u m)-Q*u.N=0 := by unfold P Q;field_simp;unfold D;ring
  have h₂ : 2+u.M-P*u.M-Q*(1-β u m)=0 := by unfold P Q;field_simp;unfold D;ring
  obtain ⟨z,hz,hh⟩ := h.needed_up hm ho P Q
  have hv := div_nonneg (mul_nonneg (mul_nonneg hP.le hd) (sq_nonneg (z.1-m.1))) hz.1.le
  have hw := div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hQ.le hk)
    (sq_nonneg (z.2-m.2))) hz.2.le
  rw [formula hm hz,h₁,h₂,at_zero ho.zero hm.1.ne' hm.2.ne] at hh
  linarith only [hh,hv,hw,ht]
end Chambers.Ascend.Dune
