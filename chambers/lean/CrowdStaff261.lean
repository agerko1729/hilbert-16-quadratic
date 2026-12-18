import CrowdShore261
/-! Coordinates of any positive rectangular normalization of
the weak secant field. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
open SecPair.Base
variable {P : SecPair.Base} {p : Raw} {M : Matrix2} {m : Plane} {c : ℝ}

def landing (P : SecPair.Base) := P.a+P.x*P.r
def denom (P : SecPair.Base) := P.r^2+1-landing P

theorem Lobe.dp (h : Lobe P) : 0<denom P := by
  unfold denom landing
  nlinarith only [h.definite,h.radial,sq_nonneg (2*P.r-P.x)]

theorem Model.axis_y (h : Model p) (hy : ang p.make m=0) : m.2=0 := by
  by_contra he
  have hh := mul_neg_of_neg_of_pos h.gap (sq_pos_of_ne_zero he)
  have hv : 0<(1-p.q)*m.1^2-p.B*m.1*m.2-p.C*m.2^2 := by
    apply pos_of_mul_pos_right (a:=4*(1-p.q)) _ (by linarith only [h.hi])
    linarith only [hh,sq_nonneg (2*(1-p.q)*m.1-p.B*m.2)]
  rw [show ang p.make m=m.2*((1-p.q)*m.1^2-p.B*m.1*m.2-p.C*m.2^2) by
    simp [ang,hom,Raw.make];ring] at hy
  exact mul_ne_zero he hv.ne' hy

structure Map (P : SecPair.Base) (p : Raw) (c : ℝ) (M : Matrix2) (m : Plane) : Prop where
  lobe : Lobe P
  model : Model p
  cp : 0<c
  direct : 0<determinant M
  send : Pushes M m (c • P.W) p.make

namespace Map
variable (h : Map P p c M m)
include h
theorem yr : M.2.2= -P.r*M.1.2 := by
  have he := h.send.angular (P.r,1)
  have hv : ang (c • P.W) (P.r,1)=0 := by
    simp [ang,hom,W,SecWeak.S,SecPair.Base.h,a,d,SecWeak.H,SecWeak.A];ring
  rw [hv,mul_zero] at he
  have hn := h.model.axis_y he
  simp [act] at hn
  linarith only [hn]

theorem vert : M.1.2≠0 := by
  intro he
  have hn := h.direct
  simp [determinant,wedge,h.yr,he] at hn

theorem xl : M.1.1=c*P.r := by
  apply mul_right_cancel₀ h.vert
  have he := congrArg Prod.snd (h.send.boundary (1,0))
  simp [act,hom,Raw.make,W,SecWeak.S,h.yr] at he
  linear_combination he

theorem xr : M.2.1=c*(1-landing P) := by
  apply mul_right_cancel₀ h.vert
  have he := congrArg Prod.snd (h.send.boundary (1,1))
  have hv := congrArg Prod.snd (h.send.boundary (-1,1))
  simp [act,hom,Raw.make,W,SecWeak.S,h.yr,h.xl] at he hv
  unfold landing d at *
  linear_combination (he-hv)/2

theorem down : M.1.2<0 := by
  have hn := h.direct
  rw [show determinant M= -M.1.2*(c*denom P) by
    simp [determinant,wedge,h.yr,h.xl,h.xr,denom];ring] at hn
  exact neg_pos.mp (pos_of_mul_pos_left hn (mul_pos h.cp h.lobe.dp).le)

theorem pin : vel p.make m=0 := by
  have he := h.send.forward 0
  have hv : vel (c • P.W) 0=0 := by rw [vel,smul_hom,←vel,h.lobe.mark.zero,smul_zero]
  simpa [act_zero,hv] using he

theorem diff : c*P.r*m.2+M.1.2*m.1= -P.r*M.1.2*c ∧
    c*(1-landing P)*m.2-P.r*M.1.2*m.1= -M.1.2*c := by
  have he := h.send.derivative 0
  have ha := congrArg (fun A : Matrix2=>A.1.2) he
  have hb := congrArg (fun A : Matrix2=>A.2.2) he
  simp [compose,act,jac,Raw.make,W,SecWeak.S,h.xl,h.xr,h.yr] at ha hb
  constructor <;> linarith only [ha,hb]
theorem ycoord : m.2*denom P= -M.1.2*(1+P.r^2) := by
  obtain ⟨ha,hb⟩ := h.diff
  apply mul_left_cancel₀ h.cp.ne'
  unfold denom
  linear_combination P.r*ha+hb

theorem xcoord : m.1*denom P=c*P.r*landing P := by
  obtain ⟨ha,hb⟩ := h.diff
  apply mul_left_cancel₀ h.vert
  unfold denom
  linear_combination (1-landing P)*ha-P.r*hb

theorem high : 0<m.2 := pos_of_mul_pos_left (h.ycoord.symm ▸
  mul_pos (neg_pos.mpr h.down) (by positivity : 0<1+P.r^2)) h.lobe.dp.le
theorem depth_peg : (act M (1,0)+m).2*denom P= -M.1.2*landing P := by
  have he := h.ycoord
  simp [act,denom] at he ⊢
  linarith only [he]
theorem offset_g : p.g*denom P= -(c*m.2)*P.r*landing P := by
  have he := (rectangular _).xy h.pin
  change m.1*m.2= -p.g at he
  linear_combination denom P*he-m.2*h.xcoord
end Map
end Chambers.Fence.Crowd
