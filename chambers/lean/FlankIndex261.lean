import DuplexEnergy261
open Set
noncomputable section
namespace Chambers.Tests.Secant
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m n : Plane} {l : ℝ}

def tilt (p : Raw) (m : Plane) (l : ℝ) :=
  m.2*l^2+(m.1-p.d-2*p.q*m.1-p.B*m.2)*l-(p.B*m.1+2*p.C*m.2+p.e)

theorem below_focus (he : vel p.make m=0) (hn : vel p.make n=0)
    (hy : 0<m.2) (hv : n.2<m.2) (ht : (tr p.make m)^2<4*det p.make m)
    (ha : p.B^2+4*(1-p.q)*p.C<0) : p.q<1 := by
  let l := (m.1-n.1)/(m.2-n.2)
  have hh := sub_pos.mpr hv
  have hx : n.1=m.1-(m.2-n.2)*l := by
    have h : l*(m.2-n.2)=m.1-n.1 := div_mul_cancel₀ _ hh.ne'
    linarith only [h]
  have h₀ : 4*m.2*tilt p m l= (2*m.2*l+m.1-p.d-2*p.q*m.1-p.B*m.2)^2
      +4*det p.make m-(tr p.make m)^2 := by
    simp [det,tr,Raw.make,tilt];ring
  have h₁ : 0<tilt p m l := by
    apply pos_of_mul_pos_right _ (by positivity : 0≤4*m.2)
    linarith only [h₀,ht,sq_nonneg (2*m.2*l+m.1-p.d-2*p.q*m.1-p.B*m.2)]
  have ha' := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  have hc := congrArg Prod.fst hn
  have hd := congrArg Prod.snd hn
  simp [vel,hom,Raw.make] at ha' hb hc hd
  rw [hx] at hc hd
  have ht : (m.2-n.2)*tilt p m l= -(m.2-n.2)^2*form p l := by
    unfold tilt form
    linear_combination hc-ha'+l*(hb-hd)
  have hk : form p l<0 := neg_of_mul_pos_right (ht ▸ mul_pos hh h₁) (neg_nonpos.mpr (sq_nonneg _))
  exact sub_neg.mp (neg_of_mul_pos_left (definite ha l) hk.le)
end Chambers.Tests.Secant