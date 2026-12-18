import SecRise261
import SecLiftPair261

/-! A double trap forces strictly positive saddle trace.
At equality we vary just the transverse linear coefficient,
retaining both finite equilibria. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f : Coeff} {p : Plane}

theorem DoubleTrap.not_falling (h : DoubleTrap f) (hk : falling f) : False := by
  have he : Tendsto (tilt f) (𝓝 (0:Plane)) (𝓝 f) := by simpa only [tilt_base] using (tilt_cont f).tendsto 0
  have hnear := h.near.and (hk.testable h.sole h.inf)
  obtain ⟨v,hu,hh,hn⟩ := ((tilt_dense h.inf h.lead h.unique).and_eventually (he.eventually hnear)).exists
  have hd := hh (h.rotor.tilted _).base
  obtain ⟨_,_,_,_,hb⟩ := hd.bands
  obtain ⟨I,J,hI,hi,_,hJ,hj,_,hne⟩ := hb.forces hd.rotor hd.sole.2.1 hd.trace hd.finite
  exact hne (hn ⟨hd.sole.1,hd.trace⟩ hu ⟨hI,hi⟩ ⟨hJ,hj⟩)

theorem DoubleTrap.same_trace (h : DoubleTrap f) (he : vel f (peg 1)=0) : 0<tr f (peg 1) := by
  by_contra! hn
  let k : Coeff := fun i => if i=8 then 1 else 0
  let G := fun (t : ℝ) => f-t • k
  have hc : Continuous G := by unfold G;fun_prop
  have ht : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 f) := by
    simpa only [G,zero_smul,sub_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and (ht.eventually h.near)).exists
  have h₁ : vel (G t) 0=0 := by simpa [vel,hom,G,k] using h.sole.1
  have h₂ : vel (G t) (peg 1)=0 := by simpa [vel,hom,peg,G,k] using he
  have hd := hh h₁
  obtain ⟨p,_,_,hp⟩ := hd.sole.companion hd.inf hd.lead
  have e := (hp _ h₂).resolve_left (by simp [peg])
  apply hd.not_falling
  intro q hq hnq
  rw [(hp _ hq).resolve_left hnq,←e,show tr (G t) (peg 1)=tr f (peg 1)-t by simp [tr,peg,G,k];ring]
  exact (sub_lt_self _ ht).trans_le hn

end Chambers.Node.Elliptic

namespace Chambers.SecPair.Route
open Wheel
variable {L : Route} {t : ℝ}
theorem Ok.positive (h : L.Ok t) : 0<tr (L.F t) (peg 1) :=
  h.double.same_trace (L.saddle _ h.valid)

end Chambers.SecPair.Route
