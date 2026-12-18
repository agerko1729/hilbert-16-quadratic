import SingleGear261
import SingleLight261
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair}
theorem Absent.returned (h : Absent (a.swing.form a.β) (-1,0)) : Absent (a.form (-a.β)) (-1,0) := by
  have h₂ := a.swing_push (-a.β)
  have hm : Absent (a.swing.form (-(-a.β))) (-1,0) := by rwa [neg_neg]
  refine ⟨fun hf => ?_,fun ha => hm.none (unmoved (-1) ▸ ha.rev.push h₂)⟩
  apply Safe.rev
  apply Safe.pull h₂
  rw [unmoved]
  apply hm.safe
  rw [Node.Focus,trace_jac,determinant_jac] at hf ⊢
  rw [←unmoved (-1),(h₂.eigenvalues _).1,(h₂.eigenvalues _).2,Node.neg_tr,Node.neg_det,neg_sq]
  exact hf

end Chambers.Twin.Pair
namespace Chambers.Twin.Branch.Mixed.Gear
open Chambers.Affine Wheel
variable {z : Gear}
def Quiet (z : Gear) := ¬Tests.At z.opposite 0
def Vacant (z : Gear) := Pair.Absent (z.data.form (-z.data.β)) (-1,0)
private theorem hi : (-1:ℝ)^2=1 := by norm_num
theorem quiet (h : z.data.Pure) : z.Quiet := by
  intro hm
  let a := z.data
  let h₁ := a.swing.frame hi a.β
  have he := hm.push h₁.inverse
  rw [←Pair.base hi,act_add,inv_act _ _ h₁.nonsingular,add_neg_cancel_right] at he
  have hp := he.rev.push (a.swing.swing_push a.β)
  rw [show a.swing.swing=a by simp [Pair.swing],Pair.unmoved] at hp
  have ht : (Chambers.field (a.form (-a.β))).trace (-1,0)≠0 := by
    rw [field_trace,Pair.rate];linarith only [h.2.2.1]
  obtain ⟨G,hG,_⟩ := hp.showUp.resolve_left ht
  obtain ⟨p,T,hp,_⟩ := Lift.of_periodic hG
  exact h.2.2.2.2.no_orbit p T hp
theorem Live.index (h : z.Live) : 0<det z.opposite 0 := Pair.mark_index h.rail.swing.good hi _
theorem Live.finite (h : z.Live) : (zeros z.opposite).Finite := h.rail.swing.mark_finite hi _
theorem Live.vacant (h : z.Live) (f : Coeff) (hs : vel f 0=0) (hd : 0<det f 0) (ht : 0<tr f 0)
    (hf : (zeros f).Finite) (hn : ¬Tests.At f 0)
    (hc : ∀K,Guard z.opposite K → (∀ p∈rim K,vel z.opposite p=0 → det z.opposite p<0) →
      ∀p∈closure (inner K),∃t u:ℝ,0<t ∧ 0≤u ∧ vel z.opposite p=vel f p+u • p+(0,t*p.2)) : z.Vacant := by
  apply Pair.Absent.returned
  apply Pair.absent h.rail.swing.good hi ((Pair.mark_trace hi _).symm.trans_ne h.time.ne')
  intro K hK hK'
  let b := z.data.swing.rail h.rail.swing.good h.rail.swing.skew hi z.data.β
  exact hn (b.draws hK hK' (z.data.swing.good_axis h.rail.swing.good hi _) (hc K hK hK') hs hd ht h.time h.finite hf)
end Chambers.Twin.Branch.Mixed.Gear