import SingleTime261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
open Offset (Raw)
namespace Port
variable (m r u A k L H b : ℝ)
def raw : Raw :=
  let q := (A-u)/L
  let e := r*H
  let c := r*(1-2*H)
  let f := (r-2*m)*H-r
  let t := (2*m-r)*H
  let w := r*(H-1)
  ⟨q,(e+t-2*q*e)/b,(-L*H^2-t*e+q*e^2)/b^2,(f-2*q*c)/b,
    (-L*H+2*L*H^2-f*e-t*c+2*q*c*e)/b^2,(e*w+L*H*(1-H)-f*c+q*c^2)/b^2,w/b⟩
def axes : Matrix2 := ((r/(2*b),1/(2*H)),((L-r^2)*k/(2*b),-r*k/(2*H)))
def shift : Plane := (r*(1-2*H)/(2*b),1-1/(2*H))
variable {m r u A k L H b} {v : ℝ}
theorem backwards (hl : 0<L) (hk : 0<k) (hh : 0<H) (hb : 0<b) :
    determinant (axes r k L H b)<0 := by
  have he : determinant (axes r k L H b)= -(L*k)/(4*b*H) := by
    simp [axes,determinant,wedge];field_simp;ring
  rw [he];exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hl hk)) (by positivity)
theorem upper : (act (axes r k L H b) (1,0)+shift r H b).2=1 := by simp [axes,act,shift]
theorem lower (hh : 0<H) (hs : H<1) : (act (axes r k L H b) (-1,0)+shift r H b).2<0 := by
  have he : (act (axes r k L H b) (-1,0)+shift r H b).2=(H-1)/H := by
    simp [axes,act,shift];field_simp;ring
  rw [he];exact div_neg_of_neg_of_pos (sub_neg.mpr hs) hh

set_option maxHeartbeats 2000000 in
theorem realize (hA : 1<A) (hv : 0<v) (hk : 0<k) (hl : 0<L) (hh : 0<H) (hb : 0<b)
    (he : A=L-r^2+2*m*r) (hz : H=(1+r^2)/L) :
    Pushes (axes r k L H b) (shift r H b)
      ((1/(2*v*k*b)) • wall v k A m r u) (-(raw m r u A L H b).make) := by
  refine ⟨(backwards hl hk hh hb).ne,fun z => ?_⟩
  have h₀ := (zero_lt_one.trans hA).ne'
  have hj := (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg r)).ne'
  ext <;> simp [pairH,hom,ext_apply,act,axes,shift,wall,F,Pair.form,P,Raw.make,raw] <;>
    field_simp <;>rw [he,hz] <;>field_simp <;>ring
end Port
end Chambers.Twin.Branch.Mixed