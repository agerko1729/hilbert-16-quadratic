import TestFocus261
import WheelSafe261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Wheel (Safe)
open Chambers.Offset (Raw)
variable {p : Raw} {m : Plane} {f : Coeff}

theorem Normal.safe (h : Normal f) (hc : cone (unpack f)) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (hd : 0 < det f 0) (hp : Present (field f) 0) : Safe f 0 := by
  have hu : ∀ᶠ d in 𝓝[>] (0:ℝ), Wheel.noPair (Wheel.bias f (-d)) := by
    filter_upwards [(Wheel.bias_limit f (-1)).eventually (persistence hc)] with d he
    rw [neg_one_mul] at he
    have hr := h.biased (-d)
    exact Wheel.unique_of_signed hr.zero (hr.test he)
  have ht : tr f 0 ≤ 0 ∧ Node.Focus (jac f 0) ∧
      (((field f).hyperbolicNest 0).Nonempty ∨ (tr f 0=0 ∧ 0 < Hopf.first f 0)) := by
    rcases hp with he|⟨G,hG,hm⟩
    · rw [field_trace] at he
      refine ⟨he.le,?_,.inr ⟨he,h.positive hc he hd⟩⟩
      rw [Node.Focus,trace_jac,determinant_jac,he]
      linarith
    have hj := (h.test hc).member ((field_eval _ _).trans h.zero) hG hm
    have ha := ((h.test hc).2 _ hG hm).1
    rw [field_trace] at ha
    have ho := (occupied_focus (show occupied f 0 from ⟨G,hj.1⟩)).2
    exact ⟨by linarith,by rwa [Node.Focus,trace_jac,determinant_jac],.inl ⟨G,hj⟩⟩
  have hr : Wheel.Rotor f := by
    refine ⟨h.zero,fun u hu => pos_of_mul_pos_right (ht.2.1.sign hu) ?_⟩
    simpa [jac] using h.pole.le
  intro K hK he
  exact (hK.guard hr hd).obstruction he (leading_of_good_infinity hi) hs hd ht.1 hu ht.2.2

def recenter (p : Raw) (m : Plane) : Coeff :=
  ![0,2*p.q*m.1+p.B*m.2+p.d,p.B*m.1+2*p.C*m.2+p.e,p.q,p.B,p.C,0,m.2,m.1,0,1,0]

theorem normal (hm : 0 < m.2) : Normal (recenter p m) := by
  refine ⟨?_,rfl,rfl,rfl,hm⟩
  simp [vel,hom,recenter]

theorem pack (hz : vel p.make m=0) : unpack (recenter p m)=p := by
  have ha := congrArg Prod.fst hz
  have hb := congrArg Prod.snd hz
  simp [vel,hom,Raw.make] at ha hb
  rcases p with ⟨q,B,C,d,e,j,g⟩
  simp [unpack,recenter]
  dsimp at ha hb
  repeat' constructor
  all_goals linarith only [ha,hb]

theorem back (hz : vel p.make m=0) (hm : 0 < m.2) : Pushes Id2 (-m) p.make (recenter p m) := by
  have h := (normal (p:=p) hm).push
  rw [pack hz] at h
  have hh : shift (recenter p m)=m := rfl
  rw [hh] at h
  simpa [inv,Id2,adj,determinant,wedge,act] using h.inverse

theorem raw_safe (h : cone p) (hz : vel p.make m=0) (hm : 0 < m.2)
    (hs : SimpleZeros p.make) (hi : ¬badInfinity p.make)
    (hd : 0 < det p.make m) (hp : Present (field p.make) m) : Safe p.make m := by
  have a := back hz hm
  have b := (a.eigenvalues m).2
  have c := Wheel.present_push a hp
  simp only [act_id,add_neg_cancel] at b c
  apply Safe.pull a
  rw [act_id,add_neg_cancel]
  exact (normal hm).safe ((pack hz).symm ▸ h) (Wheel.simple_push a hs) (mt a.inverse.infinity hi)
    (b.symm ▸ hd) c

end Chambers.Tests
