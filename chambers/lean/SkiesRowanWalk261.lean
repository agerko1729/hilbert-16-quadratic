import SkiesRowanAvoid261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Rowan
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

theorem transfer {r:Params} {z:Plane} (h:Twin p m) (hu:Plot r z) (ht:r.field.trace z<0)
    (hj:JoinedIn U (model p) (model r)):Twin r z:=by
  have hi:r.field.nest z=r.field.cycles:=by
    ext G
    exact ⟨fun hv=>hv.1,fun hv=>⟨hv,hu.zero,hu.all hv.1⟩⟩
  have he:=mk_eq_of_joined hj.symm.joined_subtype
  have hJ:=Bautin.same_count he
  have hb: (field (model r)).cycles.encard=(field (model p)).cycles.encard:=
    hJ
  have hc:=hb.trans (congrArg Prod.fst h.placed.2.2)
  refine ⟨hu,⟨(evalu ..).symm.trans hu.zero,?_⟩,hj.target_mem,?_⟩
  · change 0<tr (model r) z*(-1)
    rw [mul_neg_one,←trace];exact neg_pos.mpr ht
  rw [model_field] at hc
  unfold Affine.sizes
  simp only [model_field,hi];exact Prod.ext hc hc
structure Moves (g:ℝ→Params) (n:ℝ→Plane) (t:ℝ):Prop where
  plot:Plot (g t) (n t)
  cont:ContinuousAt (fun u=>model (g u)) t
  signs:∃I J,Banked (g t) (n t) I J
  calm:(∀ᶠu in 𝓝[<] t,Twin (g u) (n u))→¬Nonempty (Bautin.Sky.Flight (g t))
theorem Moves.sink (h:Moves g n t):(g t).field.trace (n t)<0:=h.signs.choose_spec.choose_spec.sink
theorem walk (h:Twin (g s) (n s)) (he:∀u∈Icc s t,Moves g n u) (ht:s≤t):
    Twin (g t) (n t)∧JoinedIn U (model (g s)) (model (g t)):=by
  let Q:=fun u=>Twin (g u) (n u)∧JoinedIn U (model (g s)) (model (g u))
  refine Duets.forever (Q:=Q) ⟨h,JoinedIn.refl h.live⟩ ?_ ?_ t ⟨ht,le_rfl⟩
  · intro u hu hh
    filter_upwards [(he u hu).cont.eventually (joined_close hh.1.live)] with r hr hv
    exact ⟨transfer hh.1 (he r hv).plot (he r hv).sink hr,hh.2.trans hr⟩
  intro u hu hh
  have hb:=he u (Ioc_subset_Icc_self hu)
  have hc:∀ᶠv in 𝓝[<] u,Q v:=(show ∀ᶠv in 𝓝[<] u,v∈Ioo s u from Ioo_mem_nhdsLT hu.1).mono (fun v hv=>hh v ⟨hv.1.le,hv.2⟩)
  obtain ⟨I,J,hI⟩:=hb.signs
  let k:=hb.plot
  have hf:=k.regular hI (fun e=>hb.calm (hc.mono (fun _ hv=>hv.1))
    (Vale.flight k.a k.q k.C k.simple k.pos (k.with_signs hI).crowd e))
  have ha:∀ᶠv in 𝓝 u,JoinedIn U (model (g u)) (model (g v)):=hb.cont.eventually (joined_close hf)
  obtain ⟨v,hh,hj⟩:=(hc.and (ha.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨transfer hh.1 k hb.sink hj.symm,hh.2.trans hj.symm⟩
end Chambers.Skies.Median.Haven.Rowan