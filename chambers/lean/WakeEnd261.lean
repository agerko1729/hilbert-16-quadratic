import WakeMoon261

/-! No disconnected one-cycle chamber remains in the split chart.
    Deep strong and higher-order weak labels reach ordinary
    trace-zero contacts. Both signs there are brought to the
    already connected opposite-stability class. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (Initial valueS)
theorem perturb (hi:Initial v) (hj:JoinedIn U f (F v)) (ho:One f):Keel.Exit f:=by
  have hq:=hi.well.mode.2.2.1
  have hh:v.1.1<1/3:=hi.well.bound.1.2.1
  by_cases he:(decode v).nonexceptional
  · exact Keel.trace_access hi ⟨hh,he⟩ hj ho
  have he:v.1.2=v.1.1/(1-2*v.1.1)^2:=not_ne_iff.mp he
  let W(t:ℝ):Site:=((v.1.1,v.1.2+t),v.2)
  have hv:Tendsto W (𝓝[>] (0:ℝ)) (𝓝 v):=by
    have hc:Continuous W:=by unfold W;fun_prop
    simpa only [W,add_zero,Prod.mk.eta] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,hu,hk⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    (hv.eventually (hi.near.and ((works hq).eventually (Duet.Hyper.near_join hj.target_mem))))).exists
  have hp:Fixed (W t):=⟨hh,by change v.1.2+t≠v.1.1/(1-2*v.1.1)^2;linarith only [he,ht]⟩
  exact Keel.trace_access hu hp (hj.trans hk) ho
theorem fromHigh (h:Water v) (he:See f v) (ho:One f) (ht:2<v.2.1):Keel.Exit f:=by
  have hm:Keel.Room v:=by
    change (decode v).α<(decode v).A*(decode v).β/2 ∧ (decode v).α<(decode v).A*((decode v).β-(1+(decode v).A)*(decode v).θ)
    rw [h.weak]
    exact ⟨half_pos (mul_pos h.high.mode.1 h.back),mul_pos h.high.mode.1 (sub_pos.mpr h.excess)⟩
  obtain ⟨u,⟨hu,hj⟩,hh,h₁,h₂⟩:=(he.and_eventually ((continuousAt_snd.fst.eventually_const_lt ht).and (hm.near h.high))).exists
  exact perturb ⟨⟨hu.2.1,hu.2.2.1,hh,hu.2.2.2.1,h₁,h₂⟩,hu.2.2.2.2⟩ hj ho
theorem covered (h:Shore v) (he:See f v) (ho:One f):Reached f:=by
  rcases lt_trichotomy (valueS v) 0 with hs|hs|hs
  · exact moonrise ⟨h,he,hs⟩ ho
  · rcases lt_or_ge v.2.1 (Fade.start v.1.1) with ha|ha
    · exact dim h.toWater ho he ha hs
    exact ordinary (fromHigh h.toWater he ho ((Fade.above h.high.mode.2.2.1 h.high.bound.1.2.1).trans_le ha)) ho
  exact sunrise ⟨h,he,hs⟩ ho
theorem cover_gloom (h:Sheet.Bowing.gloom f) (ho:(field f).cycles.encard=1):Sheet.Dusk f:=by
  obtain ⟨v,hs,he⟩:=offer h
  exact (covered hs he ((congrArg Prod.fst (reverse_sizes f)).trans ho)).dusk
theorem cover_snag (h:Inlet.Basin.snag f) (ho:(field f).cycles.encard=1):Sheet.Dusk f:=
  (ordinary (Keel.Snag h ho) ((congrArg Prod.fst (reverse_sizes f)).trans ho)).dusk
end Chambers.Sct.Jump.Shoal.Wake

namespace Chambers.Sct.Inlet
open Jump.Shoal.Wake (cover_gloom cover_snag)
theorem singles_count:Last.tally 1 2 2≤6:=
  Basin.squeeze (fun _ h k=>.inl (.inl (cover_gloom h k))) (fun _ h k=>.inl (.inl (cover_snag h k)))
end Chambers.Sct.Inlet