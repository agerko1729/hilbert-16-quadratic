import SctBendPoly261

/-! The moving frame at the simultaneous wall. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend.Data
open Chambers.Affine
variable (m : Data)
def r := -m.V/(m.A+m.D)
def c := (m.r-m.A)⁻¹
def a := -(m.A+m.D)*m.c
def d := m.c*(m.V-1-m.A*m.r)
def sec (z : ℝ) : Base := (((m.a,m.a*m.r^2),(2*m.a*m.r,m.d)),z)

def dr := -(m.dv+m.r*(m.da+m.dd))/(m.A+m.D)
def dc := m.c^2*(m.da-m.dr)
def d₁ := -(m.da+m.dd)*m.c-(m.A+m.D)*m.dc
def d₂ := m.d₁*m.r^2+2*m.a*m.r*m.dr
def d₃ := 2*(m.d₁*m.r+m.a*m.dr)
def d₄ := m.dc*(m.V-1-m.A*m.r)+m.c*(m.dv-m.da*m.r-m.A*m.dr)
def back (z : ℝ) : Base := (((-m.d₁,-m.d₂),(-m.d₃,-m.d₄)),z)

def frame (p : Plane) : Plane := (m.c*(m.r*p.1+p.2),m.c*(m.r*p.2-p.1))
def turn (p : Plane) : Plane :=
  (m.dc*(m.r*p.1+p.2)+m.c*m.dr*p.1,m.dc*(m.r*p.2-p.1)+m.c*m.dr*p.2)
def unframe (p : Plane) : Plane :=
  ((m.r*p.1-p.2)/(m.c*(1+m.r^2)),(m.r*p.2+p.1)/(m.c*(1+m.r^2)))
def motion (e : ℝ) (p : Plane) := m.unframe (m.jet e (m.frame p)-m.turn p)

def Basic := m.A+m.D<0 ∧ m.A<m.r
variable {m}
theorem Basic.v (h : m.Basic) : m.V= -m.r*(m.A+m.D) := by unfold r;field_simp [h.1.ne]
theorem Basic.der (h : m.Basic) : m.dv= -m.dr*(m.A+m.D)-m.r*(m.da+m.dd) := by
  unfold dr;field_simp [h.1.ne];ring
theorem Basic.pos (h : m.Basic) : 0<m.c := inv_pos.mpr (sub_pos.mpr h.2)
theorem Basic.value (h : m.Basic) : m.c*(m.r-m.A)=1 := inv_mul_cancel₀ (sub_pos.mpr h.2).ne'
theorem Basic.undo (h : m.Basic) (p : Plane) : m.frame (m.unframe p)=p := by
  ext <;> simp only [frame,unframe] <;>field_simp [h.pos.ne'] <;> ring

theorem Basic.loaded (h : m.Basic) (z : ℝ) :
    Cut.reach (m.sec z) m.r=m.c*(1+m.r^2) ∧
    Cut.scale (m.sec z) m.r=m.c ∧ Cut.bend (m.sec z) m.r=m.A ∧
    Cut.drift (m.sec z) m.r=m.D ∧ Cut.load (m.sec z) m.r=m.V := by
  have he : Cut.reach (m.sec z) m.r=m.c*(1+m.r^2) := by
    simp only [Cut.reach,sec,Base.a,Base.d,a,d]
    rw [h.v];linear_combination -m.r*h.value
  refine ⟨he,?_,?_,?_,?_⟩
  · rw [Cut.scale,he,mul_div_cancel_right₀ _ (by positivity)]
  all_goals simp only [Cut.bend,Cut.drift,Cut.load,he]
  all_goals apply (div_eq_iff (mul_pos h.pos (by positivity)).ne').mpr
  all_goals simp only [sec,Base.a,Base.b,Base.d,Base.mass,a,d]
  all_goals rw [h.v]
  · linear_combination h.value
  · linear_combination -h.value
  ring

theorem Basic.cross (h : m.Basic) (z : ℝ) : Cut.cross (m.sec z) m.r=m.frame := by
  funext p;rw [Cut.cross,(h.loaded z).2.1];unfold frame;congr 1;ring

theorem Basic.first (h : m.Basic) (z : ℝ) :
    (m.sec z).first= -m.c^2*(1+m.r^2)*m.amp := by
  unfold Base.first SecWeak.ell sec Base.a Base.b Base.d Base.h a d amp M
  rw [h.v,c];field_simp [(sub_pos.mpr h.2).ne'];ring

theorem Basic.drive (h : m.Basic) (z : ℝ) (p : Plane) :
    m.frame (vel (m.sec z).W p)=m.W (m.frame p) := by
  ext <;> simp [Base.W,sec,Base.a,Base.b,Base.h,Base.d,SecWeak.S,vel,hom,W,Q,chord,pole,L,frame,a,d] <;>
    rw [h.v,c] <;> field_simp [(sub_pos.mpr h.2).ne'] <;>ring

theorem Basic.derivative (h : m.Basic) (z : ℝ) (p u : Plane) :
    m.frame (Lyap.homD (m.sec z).W (p,1) (u,0))=m.DW (m.frame p) (m.frame u) := by
  ext <;> simp [Base.W,sec,Base.a,Base.b,Base.h,Base.d,SecWeak.S,Lyap.homD,DW,DQ,chord,pole,L,frame,a,d] <;>
    rw [h.v,c] <;> field_simp [(sub_pos.mpr h.2).ne'] <;>ring

set_option maxHeartbeats 1200000 in
theorem Basic.transport (h : m.Basic) (z y : ℝ) (p : Plane) :
    m.frame (Cut.changeAt (m.back y) p)=
      m.turn (vel (m.sec z).W p)-m.DW (m.frame p) (m.turn p)-m.rate (m.frame p) := by
  ext <;> simp [Cut.changeAt,Base.W,sec,back,Base.a,Base.b,Base.h,Base.d,SecWeak.S,vel,hom,DW,DQ,
    chord,pole,L,frame,turn,rate,d₄,d₃,d₂,d₁,a,d,dc] <;>
    rw [h.der,h.v,c] <;> field_simp [(sub_pos.mpr h.2).ne'] <;>ring
end Chambers.Sct.Bend.Data