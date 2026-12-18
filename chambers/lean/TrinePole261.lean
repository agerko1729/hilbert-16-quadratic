import TrineCenter261

/-! The initial angular turn need not be estimated pointwise
after transfer. Its two zero-height tests suffice by compactness. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data.Good
open Chambers.Affine Wheel
variable {w : Data} (h : w.Good) {q : Plane} {s : Space} {u : ℝ}
include h

theorem lift_index : 0 < det w.center 0 := by rw [←w.base,(w.frame.eigenvalues _).2]; exact h.index
theorem lift_trace : 0 < tr w.center 0 := by rw [←w.base,(w.frame.eigenvalues _).1]; exact (h.allUp one_ne_zero).2

theorem stop (hy : 0 < w.Y q) (hq : q ≠ 0) (hs : spin w.center q ≤ 0) : q.2*(vel w.center q).2 ≠ 0 := by
  intro he
  rcases mul_eq_zero.mp he with hv|hv
  · have hx : q.1 ≠ 0 := fun he => hq (Prod.ext he hv)
    have he : spin w.center q = q.1^2/w.v := by
      rw [spin,h.motion]
      unfold wedge Y
      rw [hv];field_simp [h.v.ne'];ring
    rw [he] at hs
    exact (div_pos (sq_pos_of_ne_zero hx) h.v).not_ge hs
  let z := w.pz q
  let u := w.pu q
  have hz : 0 < z := one_div_pos.mpr hy
  have hu : w.place z u=q := h.recover hy
  rw [←hu,h.field hz] at hv
  have hu' : u=0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right (pow_ne_zero 2 hz.ne'))).resolve_right
    (h.bounds.positive hz.le).ne'
  have he : z ≠ w.v := by intro he;rw [he,hu',corner] at hu;exact hq hu.symm
  have ht : spin w.center q = w.k*(z-w.v)^2*(z+w.A)*(z+w.B)*(z+w.C)/(w.v*z^3) := by
    rw [←hu,hu',spin,h.field hz]
    unfold wedge place R;field_simp [h.v.ne'];ring
  rw [ht] at hs
  have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
  exact (div_pos (mul_pos (mul_pos (mul_pos (mul_pos h.posK hh) (add_pos hz h.posA))
    (add_pos hz h.posB)) (add_pos hz h.hC)) (mul_pos h.v (pow_pos hz _))).not_ge hs

theorem leading (q : Plane) :
    hom w.center q 0 = (w.k*q.1^2-w.m*q.1*q.2-w.k*w.A*w.B*w.C*w.v*q.2^2,q.1*q.2) := by
  have he := w.frame.boundary (q.1,-q.2)
  rw [show act M (q.1,-q.2)=q by ext <;> simp [act,M]] at he
  rw [he,f,F,h.one.rectangle]
  ext <;> simp [M,act,hom,Chart.rect,row,FourRoots.Row.data,Duet.Hyper.Data.c]
  ring

theorem azimuth (hv : q.1=q.2*(u*w.H 0)) :
    ang w.center q = -q.2^3*w.H 0^2*w.U₃ 0 u := by
  have hh := h.bounds.positive (x:=0) le_rfl
  have he := (h.bounds.scale (x:=0) le_rfl).2.2.2
  simp only [P,B₁,zero_add] at he
  rw [ang,h.leading,hv]
  simp only [U₃,J,U₂,C₁,m,zero_div,zero_mul,mul_zero,zero_add,zero_sub,add_zero]
  field_simp
  linear_combination -w.k*w.C*w.v*q.2^3*he

theorem negative (hs : s ∈ disk) (hw : s.2=0) (hy : 0 < s.1.2) (hx : s.1.1 < 0)
    (ha : ang w.center s.1 = 0) : radial w.center s < 0 := by
  have he := radial_root ha
  have hb : Affine.sq s.1=1 := by simpa [hw,Affine.sq] using hs.1
  rw [hb,one_smul,h.leading,show (s.1,0)=s from Prod.ext rfl hw.symm] at he
  have ht := congrArg Prod.snd he
  change s.1.1*s.1.2 = radial w.center s*s.1.2 at ht
  rwa [←mul_right_cancel₀ hy.ne' ht]

end Chambers.Trine.Data.Good