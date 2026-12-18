import HoldPlate261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Wheel Cut
variable {P F:Base} {S B:Set Plane} {V:Plane→Plane} {x:Plane}
abbrev Pairing:= Base×Pulse
def raised (V:Plane→Plane) (u:Pairing×Plane):Base×Plane:=(u.1.1,liftMap V u.1.2.1.2 u.2)
def pushed (u:Pairing×Plane):Base×Plane:=(fresh u.1.1 u.1.2,u.2)
theorem raised_at (h:Cover V S): Tendsto (raised V) (𝓝 ((P,stage F),x)) (𝓝 (P,x)):=by
  have hc:Continuous (raised V):=by have:=h.cont;unfold raised liftMap;fun_prop
  simpa [raised,liftMap,stage] using hc.tendsto ((P,stage F),x)
theorem pushed_at : Tendsto pushed (𝓝 ((P,stage F),x)) (𝓝 (P,x)):=by
  have hc:Continuous pushed:=by unfold pushed fresh;fun_prop
  simpa [pushed,fresh,stage] using hc.tendsto ((P,stage F),x)
theorem checked_pair (h:checked P F V x) (hv:Cover V S):∀ᶠ z:Pairing×Plane in 𝓝 ((P,stage F),x),
    heavy z.1.1 V z.1.2 z.2:=by
  have hd:=h.1
  have hc:Continuous (fun z:Pairing×Plane=>vel (fnew z.1.1 z.1.2) z.2):=by
    simp only [fnew_eq];have:=Base.contW;unfold changeAt vel hom;fun_prop
  have hj:ContinuousAt (fun z:Pairing×Plane=>reaction z.1.1 V z.1.2 z.2) ((P,stage F),x):=by
    have hs:=(hd.continuousAt_fderiv one_ne_zero).comp (f:=Prod.snd) (x:=((P,stage F),x)) continuousAt_snd
    unfold reaction
    refine ContinuousAt.add ?_ (hs.clm_apply hc.continuousAt)
    have:=Base.contW;have:=hv.cont;unfold changeAt Lyap.homD vel hom;fun_prop
  have hh:Tendsto (fun z:Pairing×Plane=>(z.1.1,(raised V z).2,reaction z.1.1 V z.1.2 z.2))
      (𝓝 ((P,stage F),x)) (𝓝 (P,x,reaction P V (stage F) x)):=
    (continuous_fst.fst.tendsto _).prodMk_nhds (((continuous_snd.tendsto _).comp (raised_at hv)).prodMk_nhds hj.tendsto)
  exact ((continuous_snd.tendsto _).eventually (hd.eventually (by simp))).and
    (hh.eventually (open_complete.eventually_mem h.2))
theorem caught_pair (h:Cover V S) (hd:∀p∈sky P,checked P F V p):
    ∀ᶠ z:Pairing×Plane in 𝓝 ((P,stage F),x),raised V z∈loops → heavy z.1.1 V z.1.2 z.2:=by
  by_cases hx:x∈sky P
  · exact (checked_pair (hd _ hx) h).mono fun _ h _=>h
  have hh:(P,x)∈(closure loops)ᶜ:=hx
  filter_upwards [(raised_at h).eventually (isClosed_closure.isOpen_compl.eventually_mem hh)] with z hz he
  exact (hz (subset_closure he)).elim
end Chambers.Sct.Hold