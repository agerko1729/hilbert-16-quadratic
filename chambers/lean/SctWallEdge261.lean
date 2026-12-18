import SctFirstWall261

/-! Reversing the angular double-root path gives
    a non-strict comparison before the next collision. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
open Sct (Base)
variable (m : Motion)

def edge (s : ℝ) : Base := (((m.A (-s),m.B (-s)),(m.H (-s),m.D (-s))),m.T (-s))
def intensity (s : ℝ) := m.A (-s)*m.speed (-s)+m.D (-s)*m.gain (-s)
def clearEdge (s : ℝ) :=
  Gap (m.A (-s)) (m.B (-s)) (-m.H (-s)) ∧ 0<m.intensity s ∧
    0<m.T (-s) ∧ m.R (-s)<0 ∧ (m.edge s).first<0

theorem smoothB : ContDiff ℝ 1 m.B := by unfold B D root T;fun_prop (disch:=intros;positivity)
theorem smoothD : ContDiff ℝ 1 m.D := by unfold D root T;fun_prop (disch:=intros;positivity)
theorem smoothH : ContDiff ℝ 1 m.H := by unfold H R D root T;fun_prop (disch:=intros;positivity)
theorem cSpeed : Continuous m.speed := by unfold speed root T;fun_prop (disch:=intros;positivity)
theorem cGain : Continuous m.gain := by have :=m.cSpeed;have :=m.cD;unfold gain T;fun_prop
theorem cPush : Continuous m.push := by have :=m.cGain;have:=m.cSpeed;unfold push T;fun_prop
theorem cEdge : Continuous m.edge := by
  have:=m.cD;have:=m.cH;have:=m.cB;have:=m.cA;unfold edge T;fun_prop
theorem cIntensity : Continuous m.intensity := by
  have:=m.cD;have:=m.cA;have:=m.cGain;have:=m.cSpeed;unfold intensity;fun_prop

theorem openEdge : IsOpen {s | m.clearEdge s} := by
  have hD:=m.cD;have hH:=m.cH;have hB:=m.cB;have hA:=m.cA
  have ha : Continuous (fun s => 4*m.A (-s)*m.B (-s)) := by fun_prop
  have hh : Continuous (fun s => (-m.H (-s))^2) := by fun_prop
  have ht : Continuous (fun s => m.T (-s)) := by unfold T;fun_prop
  exact ((isOpen_lt continuous_const (m.cA.comp continuous_neg)).inter (isOpen_lt hh ha)).inter
    ((isOpen_lt continuous_const m.cIntensity).inter ((isOpen_lt continuous_const ht).inter
    ((isOpen_lt (m.cR.comp continuous_neg) continuous_const).inter
      (isOpen_lt (Base.cont_first.comp m.cEdge) continuous_const))))

theorem edge_wall (s : ℝ) : (m.edge s).cubic (m.edge s).z=0 ∧ (m.edge s).k=(m.edge s).w := by
  simp [Base.cubic,Base.k,Base.w,edge,Base.h,Base.a,Base.b,Base.d,Base.z,A,B,H,R]
  constructor <;>ring
theorem flow_edge (s : ℝ) : HasDerivAt (fun x => m.D (-x)) (-m.speed (-s)) s := by
  simpa only [Function.comp_def,mul_neg_one] using (m.d_diff (-s)).comp s (hasDerivAt_neg s)
theorem first_rate (s : ℝ) : HasDerivAt (fun x => (m.edge x).first)
    (-m.intensity s*(1+3*m.T (-s)^2)) s := by
  let u := -s
  have hi := m.cubic_speed u 0 1
  change _+3*m.speed u*SecWeak.D _ _ _ (0,1)=_ at hi
  simp [SecWeak.D] at hi
  have he := (((m.a_diff u).add ((m.b_diff u).const_mul 3)).mul (m.d_diff u)).sub
    (((((m.a_diff u).add ((m.b_diff u).const_mul 2)).sub_const 1)).mul (m.h_diff u))
  apply (he.comp s (hasDerivAt_neg s)).congr_deriv
  dsimp only [intensity,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,u] at *
  linear_combination -hi+m.push (-s)*(m.weight (-s))

variable {m} {s : ℝ}

theorem speed_edge (h : Gap (m.A (-s)) (m.B (-s)) (-m.H (-s))) : 0<m.speed (-s) := by
  have he := h.pos (p:=(m.T (-s),1)) (by simp)
  have hq : 0<m.quad (-s) (m.T (-s)) := by simpa [SecWeak.D,quad,sub_eq_add_neg] using he
  exact pos_of_mul_pos_right ((m.value_id (-s)) ▸ mul_pos (by norm_num) hq) (by positivity)

theorem clear_of_gap (hg : Gap (m.A (-s)) (m.B (-s)) (-m.H (-s))) (hd : 0≤m.D (-s))
    (hr : m.R (-s)<0) (ht : 0<m.T (-s)) (hf : (m.edge s).first<0) : m.clearEdge s := by
  have hspeed:=speed_edge hg
  have hgain : 0<m.gain (-s) := by
    unfold gain
    linarith only [mul_pos hspeed ht,(m.invariants (-s)).1,hr,ht]
  exact ⟨hg,add_pos_of_pos_of_nonneg (mul_pos hg.1 hspeed) (mul_nonneg hd hgain.le),ht,hr,hf⟩

end Chambers.SecWeak.Contact.Motion

namespace Chambers.Sct.Base
open SecWeak.Contact (Motion)
variable {P : Base}

def path (P : Base) := SecWeak.Contact.make P.a P.b P.d P.z

theorem Junction.start (h : P.Junction) : P.path.edge 0=P := by
  let m:=P.path
  have ht : m.T 0=P.z := sub_zero _
  have hd : m.D 0=P.d := by
    unfold Motion.D Motion.root
    rw [ht]
    change (P.d+P.mass*P.z)/Real.sqrt (1+P.z^2)*Real.sqrt (1+P.z^2)-P.mass*P.z=P.d
    rw [div_mul_cancel₀ _ (by positivity)];ring
  have hi:=h.wall;unfold k w at hi
  have hb : m.B 0=P.b := by
    rw [Motion.B,hd,ht]
    change (P.a+2*P.b-1+2*P.d*P.z-3*P.z^2)/3=P.b
    linarith only [hi]
  have ha : m.A 0=P.a := by
    rw [Motion.A,hb];change 1+(P.a+2*P.b-1)-2*P.b=P.a;ring
  have hh : m.H 0=P.h := by
    rw [Motion.H,Motion.R,hd,ht]
    have he:=h.zero;unfold cubic at he
    linarith only [he,congrArg (·*P.z) hi]
  change m.edge 0=P
  rw [Motion.edge,neg_zero,ha,hb,hh,hd,ht];rfl

theorem Junction.clear (h : P.Junction) : P.path.clearEdge 0 := by
  have hh := h.start
  let m:=P.path
  have ht : (m.edge 0).Junction := hh.symm ▸ h
  exact Motion.clear_of_gap ht.gap ht.trace (sub_neg.mpr ht.upper) ht.slope ht.negative
end Chambers.Sct.Base
