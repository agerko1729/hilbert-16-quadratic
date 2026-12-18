import ShoalTiny261
/-! The coefficient surface and its equilibrium
    inequalities, including possible opposite contact. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)

open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
def Proper (v:Site):=ChamberWeakWall.Wall (decode v) ∧ 0<v.1.1
theorem proper (hw:High (decode v)) (he:Excess v) (hk:Quint v):Proper v:=by
  obtain ⟨a,h⟩:=peak hw he
  have ht:=(focus h hk.1).2
  have hf:=(div_eq_iff ht.beta.ne').mp (sub_eq_zero.mp hk.2.1)
  have hh:=hw.bound.1.2.2.2
  rw [hf] at hh
  have hm:=pos_of_mul_pos_left hh ht.beta.le
  unfold Params.f at hm
  have ha:0<1-(decode v).p:=by
    rw [sub_pos,Params.p,div_lt_one (by linarith only [ht.pos])];linarith only []
  have hl:=sub_pos.mp (pos_of_mul_pos_right ((div_pos_iff_of_pos_right ht.kp).mp hm) ha.le)
  exact ⟨⟨ht.pos,hw.mode.2.2.1.ne',by linarith only [ht.lo],hw.bound.1.2.1,hw.mode.2.1,ht.beta,
    hk.1,hf.trans (mul_comm ..),hk.2.2,hl⟩,h.q⟩

theorem Proper.well (h:Proper v):High (decode v):=Cove.high h.1 h.2
theorem Proper.excess (h:Proper v):Excess v:=Fade.excess h.1
theorem Proper.quint (h:Proper v):Quint v:=by
  refine ⟨h.1.zero,?_,h.1.star⟩
  unfold Fade.score;rw [h.1.cubic,mul_div_cancel_left₀ _ h.1.bp.ne',sub_self]
theorem Proper.peak (h:Proper v):∃a,Peak v a:=Shoal.peak h.well h.excess
theorem Proper.domain (h:Proper v):Domain (axis v):=Fade.domain h.1 h.2
theorem Proper.general (h:Proper v):ChamberLoopMass.General (decode v):=by
  have hw:=h.well
  have he:=h.excess
  have ha:2<(decode v).A:=(above h.2 h.1.hi).trans h.domain.2.2.2.1
  exact ⟨hw.bound.1.1,hw.bound.1.2.1,hw.bound.2.1,hw.mode.2.1,hw.bound.2.2.1,
    (mul_le_mul_of_nonneg_right (by linarith only [ha]) hw.bound.1.2.2.2.le).trans_lt he,he⟩
def Clean (v:Site):=Proper v ∧ Wet v ∧ ¬circuit (F v)
theorem Clean.near (h:Clean v):∀ᶠ w in 𝓝 v,Wet w ∧ (High (decode w) → ¬circuit (F w)):=
  (h.2.1.near h.1.2).and (h.1.well.no_circuit h.2.2)
theorem clean_near (h:Clean (tower z)):∀ᶠ w in 𝓝 z,Clean (tower w):=by
  have hk:Domain z:=h.1.domain
  filter_upwards [hk.near,hk.smooth.continuousAt.eventually h.near] with w hw hh
  have ht:Proper (tower w):=⟨hw.wall,hw.1⟩
  exact ⟨ht,hh.1,hh.2 ht.well⟩

end Chambers.Sct.Jump.Shoal
