import SctBendWide261
import SctJetTerminal261

/-! Simultaneous angular and finite collisions
    in the moving secant frame. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend.Data
variable (m : Data) (t : ℝ)

def angular := (1+m.r*t)/(t-m.r)
def value := -t^3-m.D*t^2-m.M*t+m.A
def slope := 3*t^2+2*m.D*t+m.M
def pairZero := m.value t=0 ∧ m.slope t=0
def ratio := m.A/m.D

variable {m t}

theorem Basic.chord_map (h : m.Basic) (ht : m.r<t) :
    let z:=m.angular t
    let P:=m.sec z
    (t-m.r)^3*(m.r-m.A)*P.cubic z= -(1+m.r^2)^2*m.value t ∧
    (t-m.r)^2*(m.r-m.A)*(P.w-P.k)=(1+m.r^2)*((m.r-t)*m.slope t-3*m.value t) := by
  dsimp only
  unfold Base.cubic Base.w Base.k sec Base.a Base.b Base.d Base.h Base.z Data.value slope angular M a d c
  rw [h.v]
  constructor <;>field_simp [(sub_pos.mpr h.2).ne',(sub_pos.mpr ht).ne'] <;>ring

theorem Basic.both (h : m.Basic) (ht : m.r<t) :
    let P:=m.sec (m.angular t)
    P.cubic P.z=0 ∧ P.k=P.w ↔ m.pairZero t := by
  let P:=m.sec (m.angular t)
  obtain ⟨he,hf⟩:=h.chord_map ht
  change _*P.cubic P.z=_ at he
  change _*(P.w-P.k)=_ at hf
  have hp:=sub_pos.mpr ht
  have hq:=sub_pos.mpr h.2
  change (P.cubic P.z=0 ∧ P.k=P.w) ↔ _
  constructor
  · rintro ⟨ha,hb⟩
    rw [ha,mul_zero] at he
    have he:=(mul_eq_zero.mp he.symm).resolve_left (by apply neg_ne_zero.mpr;positivity)
    rw [he,hb,sub_self,mul_zero,mul_zero,sub_zero] at hf
    exact ⟨he,(mul_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left (by positivity))).resolve_left (sub_ne_zero.mpr ht.ne)⟩
  rintro ⟨ha,hb⟩
  rw [ha,mul_zero] at he
  rw [ha,hb,mul_zero,mul_zero,sub_self,mul_zero] at hf
  exact ⟨(mul_eq_zero.mp he).resolve_left (by positivity),(sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (by positivity))).symm⟩

theorem Basic.trace_id (h : m.Basic) : m.d*(m.V+m.A*(m.A+m.D))=m.τ := by
  unfold d τ
  rw [h.v,c];field_simp [(sub_pos.mpr h.2).ne'];ring

theorem Basic.amp_id (h : m.D≠0) : m.amp= -m.D*(1+m.V-(2*m.V-1)*m.ratio) := by
  unfold amp M ratio;field_simp;ring

end Chambers.Sct.Bend.Data
