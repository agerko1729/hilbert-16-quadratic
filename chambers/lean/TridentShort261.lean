import TridentDeck261
import AscendBasinEqual261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles (Params Loop)
open ChamberFlightRadius (euclid)
open ChamberFlightPeriod (offset)
open Ascend.Basin (Area code form Patch Parcel)
variable {p:Params} {m:Plane} {r:ℝ}

open Bautin (model)
open ChamberPeriodicLimit (first)
theorem faster (z:Plane):1≤Lift.speed z:=by
  have he:=(Lift.up_disk z).1
  rw [Lift.height] at he
  have hp:=Lift.speed_pos z
  have hu:(Lift.speed z)⁻¹ ≤ 1:=by
    nlinarith only [he,sq_nonneg (Lift.up z).1.1,sq_nonneg (Lift.up z).1.2]
  exact (inv_le_one₀ hp).mp hu
theorem unlift {f:Coeff} {F:FourCycles.Field} {D:ℝ}
    (h:∀ z T,ClosedOrbit f z T → T<D) (he:field f=F) (L:Loop F) (hL:first L):L.T≤D:=by
  subst F
  have hp:=h _ _ (Lift.lift_closed L hL)
  let j:=Lift.clock L
  have hh:Monotone (fun t=>j.iso t-t):=by
    apply monotone_of_deriv_nonneg (fun t=>((j.deriv t).fun_sub (hasDerivAt_id' t)).differentiableAt)
    intro t
    rw [((j.deriv t).fun_sub (hasDerivAt_id' t)).deriv]
    exact sub_nonneg.mpr (faster _)
  have ht:=hh L.pos.le
  change j.iso 0-0≤j.iso L.T-L.T at ht
  rw [j.zero,sub_self] at ht
  exact (sub_nonneg.mp ht).trans hp.le

theorem Sound.noCircuit (h:Sound p m) (hc:¬circuit (model p)):Bounded p m:=by
  obtain ⟨D,hD⟩:=Limit.simple_period_bound (h.toArea.negative_simple h.dn h.mark h.up h.det)
    h.toArea.infinity hc
  intro _ _
  obtain ⟨K,B,hK,hB,hpack⟩:=pack h.toArea h.dn
  have hh:∀ᶠ v:Patch in 𝓝 (code p),∀ z T,ClosedOrbit (model (form v)) z T → T<D:=
    (Ascend.Basin.model_cont (v:=code p) h.toArea.toIndex).eventually hD
  refine ⟨K,D,hK,?_⟩
  filter_upwards [continuousAt_fst.eventually hpack,continuousAt_fst.eventually hh,
    continuousAt_snd.snd.eventually_const_lt h.up,continuousAt_fst.eventually (vicinity h.toArea h.dn)]
    with w hw hd hy hi L P u hL _ _ he hm _
  have hr:=hi.1.hp
  obtain ⟨a⟩:=FourCycles.Saddle.nonempty_twoArcs_of_range hr.1 hr.2.2.2 L hy hm
  exact ⟨fun z e=>(hw _ L (FourCycles.enclosed_good hm he) hy hm a.pos z e).1,
    unlift hd (Ascend.model_field _) L hL⟩
end Chambers.Trident