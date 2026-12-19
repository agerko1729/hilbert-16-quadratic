import AscendDuneSway261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream
variable {t:ℝ} {g:ℝ→Params}
theorem Land.path (h:Land f (g 0)) (ht:0<t)
    (hg:∀s∈Icc 0 t,ContinuousAt (fun x=>codeP (g x)) s)
    (hk:∀s∈Icc 0 t,Trim (g s) ∧ Good (g s))
    (hm:∀s∈Ico 0 t,0<(g s).θ)
    (hh:∀s∈Ioc 0 t,(∀u∈Ico 0 s,Land f (g u)) → ¬Nonempty (Flight (g s))) : Land f (g t):=by
  have hc (s:ℝ) (hs:s∈Ioc 0 t) (h₀:∀u∈Ico 0 s,Land f (g u)):Land f (g s):=by
    obtain ⟨hb,ha⟩:=hk _ (Ioc_subset_Icc_self hs)
    refine ⟨hb,ha,?_,arrived_left hs.1 (hg _ (Ioc_subset_Icc_self hs)) (fun _ hu=>(h₀ _ hu).arrives)⟩
    intro he
    rcases ha.toSun.emits ha.pure he with hr|hr
    · exact hh _ hs h₀ hr
    obtain ⟨u⟩:=hr
    exact Wing.impossible u ha.toSun.flip.range hb.toCourse.back
  apply hc _ ⟨ht,le_rfl⟩
  intro s hs
  have hi {u} (hv:u∈Icc 0 s):u∈Ico 0 t:=⟨hv.1,hv.2.trans_lt hs.2⟩
  apply Duets.forever (Q:=fun u=>Land f (g u)) h _ _ s ⟨hs.1,le_rfl⟩
  · intro u hv hu
    have hr:=hg _ (Ico_subset_Icc_self (hi hv))
    have ha:Sun (param (codeP (g u))):=by rw [Shelf.recover];exact hu.toSun
    have hx:=hr.eventually (keeps hu.arrives ha hu.sustains)
    have hb:=Limit.simple_no_circuit (fun _ he=>(hu.good.pure _ he).ne') hu.toSun.infinity hu.safe
    have hd:∀ᶠw in 𝓝 (codeP (g u)), ¬circuit (model (param w)):=by
      rw [←Shelf.recover (g u)] at hb
      exact (Shelf.works ha.left).eventually hb
    filter_upwards [hx,hr.eventually hd] with y hy hd hv
    obtain ⟨hp,hw⟩:=hk _ (Ico_subset_Icc_self (hi hv))
    rw [Shelf.recover] at hd
    have he:Course (param (codeP (g y))):=by rw [Shelf.recover];exact hp.toCourse
    exact ⟨hp,hw,hd,hy he.altitude (by rw [Shelf.recover];exact hm _ (hi hv))⟩
  intro u hv
  exact hc _ ⟨hv.1,hv.2.trans hs.2.le⟩
end Stream

end Chambers.Ascend.Dune
