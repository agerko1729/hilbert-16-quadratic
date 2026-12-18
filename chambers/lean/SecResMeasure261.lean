import SecAngularSlice261

/-! At a resonant saddle a double angular root cannot
occur on the side where the angular turn decreases
saddle trace. This is a direct velocity comparison,
valid also at the first repeated node. -/
open Set
noncomputable section
namespace Chambers.SecPair
open Chambers.Affine Node Node.Elliptic Wheel Gauge
variable {f g : Coeff} {z : ℝ} {P : Base}

def Strength (f : Coeff) := ∀ t : ℝ,0<wedge (act (jac f 0) (t,1)) (hom f (t,1) 0)
theorem Strength.left (h : Strength f) {M : Matrix2} (hd : 0<determinant M) : Strength (leftPair f M) := by
  intro z
  rw [jac_left,act_comp,SaddleForm.left_spec,act_wedge]
  exact mul_pos hd (h z)

theorem Base.Valid.power (w : P.Valid) (t : ℝ) : Strength (P.F t) := by
  apply Strength.left _ (w.norm t)
  intro z
  have h := w.gap.pos (p:=(z,1)) (by simp)
  rw [show wedge (act (jac P.W 0) (z,1)) (hom P.W (z,1) 0)=SecWeak.D P.a P.v (-P.h) (z,1)
    by simp [wedge,act,jac,hom,Base.W,SecWeak.S,SecWeak.D];ring]
  exact h

structure Resonant (f : Coeff) : Prop where
  sole : Sole f
  other : vel f (peg 1)=0
  zero : tr f (peg 1)=0
  mark : 0<tr f 0
  focus : tr f 0 ^2≤4*det f 0
  inf : LeadingRegular f
  lead : leadingTag f=0
  up : 0<f 7
  gap : Strength f

namespace Resonant
variable (h : Resonant f)
include h

theorem relations : f 3= -f 1 ∧ f 9= -f 7 ∧ f 10=f 1-f 8 := by
  have hv := h.sole.1
  have ht := h.other
  have he := h.zero
  simp [peg,vel,hom,tr] at hv ht he
  constructor
  · linarith only [hv.1,ht.1]
  constructor <;> linarith [hv.1,hv.2,ht.1,ht.2]

theorem known : f 9≠0 := h.relations.2.1.trans_ne (neg_ne_zero.mpr h.up.ne')

theorem pace (x u : ℝ) :
    Gauge.pace x u (jac f (peg 1))= -f 7*u-(f 2+f 4)+x*f 1 := by
  simp [Gauge.pace,jac,peg,h.relations.1,h.relations.2.1,h.relations.2.2];ring

theorem shape (z : ℝ) : 0≤f 7*z^2+(f 8-f 1)*z-f 2 := by
  have hh := h.focus
  simp [tr,det] at hh
  apply nonneg_of_mul_nonneg_right _ h.up
  nlinarith only [hh,sq_nonneg (2*f 7*z+f 8-f 1)]

theorem negative (hz : ang f (z,1)=0) : (hom f (z,1) 0).2<0 := by
  have hh := h.gap z
  have hv : (hom f (z,1) 0).1=z*(hom f (z,1) 0).2 := by unfold ang at hz;linarith only [hz]
  by_contra! hn
  unfold wedge at hh
  rw [hv] at hh
  simp [act,jac] at hh
  linarith only [hh,mul_nonneg (h.shape z) hn]

theorem collision (hd : Angle.D f=0) : 0<Angle.K f := by
  let z := Angle.x f/2
  have hx : Angle.x f=2*z := by unfold z;ring
  have hu : Angle.u f=z^2 := by
    have hh : Angle.x f^2=4*Angle.u f := Cardano.merged hd
    rw [hx] at hh;linarith only [hh]
  have he : ang f (z,1)=0 := by rw [Angle.angular h.known hd.ge,hx,hu];ring
  have hn := h.negative he
  obtain ⟨h₁,h₂,_⟩ := Angle.coeff h.known hd.ge
  obtain ⟨h₃,h₄,h₅⟩ := h.relations
  rw [hx,h₃,h₄,h₅] at h₁
  rw [hx,hu,h₄] at h₂
  simp [hom,h₄,h₅] at hn
  change 0<Gauge.pace (Angle.x f) (Angle.u f) (jac f (peg 1))
  rw [h.pace,hx,hu]
  linarith only [hn,h₂,h.shape z,congrArg (z*·) h₁]

theorem slice (hd : 0<Angle.D f) : (Angle.view f).Valid :=
  ⟨h.sole,h.other,Cardano.strict hd,Angle.fitting h.known hd.le,h.inf,h.lead,h.mark.le,h.focus,
    show 0<(jac f 0).1.2 by simpa [jac] using h.up⟩

end Resonant
end Chambers.SecPair
