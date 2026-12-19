import CrestWorks261
import TridentTight261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
variable {u:ℝ}

open Bautin (model)
theorem track_high (h:Area p) (hq:p.q<0) (he:x∈track p m s J):0≤Trident.Y p (x+m):=by
  by_contra! hn
  let v:Pair×Plane:=(((code p,m),s),x)
  have ha:ContinuousAt (fun w:Pair×Plane=>(w.1.1.1,w.2+w.1.1.2)) v:=by fun_prop
  have hb:ContinuousAt (fun w:Pair×Plane=>Trident.Y (form w.1.1.1) (w.2+w.1.1.2)) v:=
    (Trident.cont_data h hq (x+m)).2.2.comp_of_eq ha rfl
  obtain ⟨K,B,_,_,hK⟩:=Trident.pack h hq
  apply in_track he
  filter_upwards [hb.eventually_lt_const hn,continuousAt_fst.fst.fst.eventually hK] with w hw hh hv
  obtain ⟨ha,hs,ht,r,_,H,hr⟩:=hv
  have hd:=ceiling ha H.zero H.pos H.surrounds hs ht
  have hG:=FourCycles.enclosed_good H.surrounds H.zero
  exact hw.not_ge (hh _ H.L hG H.pos H.surrounds (fun t=>(hd _ (mem_range_self t)).1)
    _ ((ring_iff H).mp hr)).2.1.le
theorem track_free (h:Area p) (hn:SimpleZeros (model p)) (hu:¬circuit (model p))
    (hm:m∈p.field.good) (hy:0<m.2) (hj:0<J) (he:x∈track p m s J):p.field.eval (x+m)≠0:=by
  intro hx
  let v:Pair×Plane:=(((code p,m),s),x)
  let D:=𝓝[occurs J] v
  have:D.NeBot:=mem_closure_iff_nhdsWithin_neBot.mp he
  let l:=Ultrafilter.of D
  have hl:(l:Filter (Pair×Plane))≤𝓝 v:=(Ultrafilter.of_le D).trans nhdsWithin_le_nhds
  let A:=fun w:Pair×Plane=>model (form w.1.1.1)
  let P:=fun w:Pair×Plane=>w.2+w.1.1.2
  have h₁:ContinuousAt A v:=(Ascend.Basin.model_cont (v:=code p) h.toIndex).comp_of_eq continuousAt_fst.fst.fst rfl
  have h₂:ContinuousAt P v:=by unfold P;fun_prop
  have hea:∀ᶠ i in (l:Filter (Pair×Plane)),i∈occurs J:=Ultrafilter.of_le D self_mem_nhdsWithin
  have hb:∀ᶠ i in (l:Filter (Pair×Plane)),∃ G,(field (A i)).PeriodicOrbit G ∧ P i∈G:=by
    filter_upwards [hea] with w hw
    obtain ⟨_,_,_,r,_,H,hr⟩:=hw
    exact ⟨_,H.periodic,(ring_iff H).mp hr⟩
  obtain ⟨z,hz,he'⟩:=Limit.periodic_point (h₁.tendsto.mono_left hl) hn h.infinity hu hb
  have hh:z=x+m:=tendsto_nhds_unique hz (h₂.tendsto.mono_left hl)
  rw [hh] at he'
  rcases he' with he'|⟨G,hG,hw⟩
  · have ha:x+m≠m:=fun e=>track_ne hm hj he (by simpa using e)
    exact h.other_trace hx hm.1 hy (FourCycles.good_det hm).le ha
      ((field_trace ..).trans he'.2)
  obtain ⟨z,T,hz,hh⟩:=Lift.of_periodic hG
  obtain ⟨t,ht⟩:=hh.symm ▸ mem_image_of_mem Lift.up hw
  have hpos:0<(z t).2:=by rw [ht];exact up_pos _
  have hu:=hz.toTrajectory.affine_moving hpos.ne'
  rw [ht,Lift.affine_up,←field_eval] at hu
  exact hu hx
end Chambers.Crest