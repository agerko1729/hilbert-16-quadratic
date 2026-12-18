import SctDecode261
import SctRoot261

/-! The resonant saddle section. In unit secant coordinates
    the source trace is minus d and the saddle trace vanishes. -/
open Set
noncomputable section
namespace Chambers.Sct.Base
open Chambers.Affine
open Wheel (peg Rotor)
open Node.Elliptic (Sole)
variable (P : Base)

def e := P.h-P.d
def R : Coeff := ![0,0,-1,0,1-P.a,P.e,0,1,-P.d,-1,P.d,-P.b]
def L (u : Plane) := 1-(1-P.a)*u.1-P.e*u.2

structure Resonant : Prop where
  gap : SecWeak.Gap P.a P.b (P.a*P.d-P.e)
  zero : P.cubic P.z=0
  middle : P.w<P.k
  pos : 0<P.z
  time : P.d≤0
  focus : -2<P.d

theorem r_eval (u : Plane) (s : ℝ) : hom P.R u s=
    ((-s+(1-P.a)*u.1+P.e*u.2)*u.2,(u.1-P.d*u.2)*(s-u.1)-P.b*u.2^2) := by
  ext <;> simp [hom,R] <;> ring
theorem r_line (u : Plane) : hom P.R u ((1-P.a)*u.1+P.e*u.2)=
    (0,-SecWeak.D P.a P.b (P.a*P.d-P.e) (u.1-P.d*u.2,u.2)) := by
  rw [r_eval];ext <;> simp [SecWeak.D] <;> ring
theorem markR : vel P.R 0=0 ∧ tr P.R 0= -P.d ∧ det P.R 0=1 := by simp [vel,hom,tr,det,R]
theorem otherR : vel P.R (peg 1)=0 ∧ tr P.R (peg 1)=0 ∧ det P.R (peg 1)= -P.a := by
  simp [vel,hom,tr,det,R,peg];ring
theorem gapR (ha : 0<P.a) (hl : LeadingRegular P.R) (hs : ∀ p,vel P.R p=0→p.2=0) :
    SecWeak.Gap P.a P.b (P.a*P.d-P.e) := by
  refine ⟨ha,?_⟩
  by_contra! hm
  let v := P.a*P.d-P.e
  let t := Real.sqrt (v^2-4*P.a*P.b)
  have ht : t^2=v^2-4*P.a*P.b := Real.sq_sqrt (sub_nonneg.mpr hm)
  let x := (t-v)/(2*P.a)
  have hx : P.a*x^2+v*x+P.b=0 := by unfold x;field_simp;nlinarith only [ht]
  let y := x+P.d
  let s := (1-P.a)*y+P.e*1
  have he : hom P.R (y,1) s=0 := by
    rw [show s=(1-P.a)*(y,1).1+P.e*(y,1).2 from rfl,r_line]
    simp [SecWeak.D,y,v] at hx ⊢
    linarith only [hx]
  by_cases hn : s=0
  · rw [hn] at he;exact hl _ (by simp) he
  have hv : vel P.R (y/s,1/s)=0 := by
    have hh : s^2 • vel P.R (y/s,1/s)=hom P.R (y,1) s := by
      ext <;> simp [vel,hom] <;> field_simp
    rw [he] at hh
    exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hn)
  exact one_div_ne_zero hn (hs _ hv)

variable {P}
namespace Resonant
variable (h : P.Resonant)
include h
theorem above : 1+P.b<P.a := by
  have hm:=h.middle
  unfold w k at hm
  linarith only [hm,sq_nonneg P.z,mul_nonpos_of_nonpos_of_nonneg h.time h.pos.le]
theorem large : 1<P.a := lt_trans (lt_add_of_pos_right _ h.gap.bpos) h.above
theorem positive : 0<P.e := by
  have hm:=h.middle
  have hz:=h.zero
  unfold w k at hm
  unfold cubic at hz
  unfold e
  linarith only [hz,mul_lt_mul_of_pos_right hm h.pos,pow_pos h.pos 3,
    mul_nonpos_of_nonpos_of_nonneg h.time (sq_nonneg P.z)]
theorem width : 0<P.w := by
  unfold w;linarith only [h.gap.bpos,sq_nonneg P.z,mul_nonpos_of_nonpos_of_nonneg h.time h.pos.le]
theorem root : RawBase.root P.1 P.z :=
  ⟨h.zero,(RawBase.test _ _).symm.trans_lt (sub_neg.mpr h.middle)⟩
theorem axis {u : Plane} {s : ℝ} (hu : hom P.R u s=0) : u.2=0 := by
  by_contra! hn
  have hh := congrArg Prod.fst (P.r_eval u s)
  rw [hu] at hh
  have ha := (mul_eq_zero.mp hh.symm).resolve_right hn
  rw [show s=(1-P.a)*u.1+P.e*u.2 by linarith only [ha],r_line] at hu
  have hk := h.gap.pos (p:=(u.1-P.d*u.2,u.2)) (fun e => hn (congrArg Prod.snd e))
  exact (neg_neg_of_pos hk).ne (congrArg Prod.snd hu)
theorem lead : LeadingRegular P.R := by
  intro p hp he
  have hn := h.axis he
  rw [r_eval,hn] at he
  have hx : p.1=0 := by simpa using congrArg Prod.snd he
  exact hp (Prod.ext hx hn)
theorem all (p : Plane) (hp : vel P.R p=0) : p=0∨p=peg 1 := by
  have hn := h.axis hp
  rw [vel,r_eval,hn] at hp
  have hx : p.1*(1-p.1)=0 := by simpa using congrArg Prod.snd hp
  rcases mul_eq_zero.mp hx with hx|hx
  · exact .inl (Prod.ext hx hn)
  exact .inr (Prod.ext (sub_eq_zero.mp hx).symm hn)
theorem sole : Sole P.R := by
  refine ⟨P.markR.1,by rw [P.markR.2.2];norm_num,?_⟩
  intro p hp hn
  rw [(h.all p hp).resolve_left hn,P.otherR.2.2]
  exact neg_neg_of_pos h.gap.1
theorem rotor : Rotor P.R := by
  have hf : Node.Focus (jac P.R 0) := by
    rw [Node.Focus,trace_jac,determinant_jac,P.markR.2.1,P.markR.2.2]
    nlinarith only [h.time,h.focus]
  have hv : 0<(jac P.R 0).1.2 := by simp [jac,R]
  exact ⟨h.sole.1,fun _ hp => pos_of_mul_pos_right (hf.sign hp) hv.le⟩

end Resonant
end Chambers.Sct.Base
