import SkiesHollyAvoid261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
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

variable {a r u:ℝ}

def circle (P:Coeff×Plane):=tr P.1 P.2^2-4*det P.1 P.2
theorem circle_ct:Continuous circle:=(Zeros.tr_continuous.pow 2).sub (continuous_const.mul Zeros.det_continuous)
theorem circle_eq (p:Params) (m:Plane):circle (model p,m)=p.field.trace m^2-4*p.field.det m:=by
  unfold circle;rw [←field_trace,←field_det,model_field]
theorem transfer {r:Params} {z:Plane} (h:Alone p m) (hu:Beacon v r z) (ht:r.field.trace z<0)
    (hj:JoinedIn U (model p) (model r)):Alone r z:=by
  have hi:r.field.nest z=r.field.cycles:=by
    ext G
    exact ⟨fun hv=>hv.1,fun hv=>⟨hv,hu.zero,hu.all hv.1⟩⟩
  have he:=mk_eq_of_joined hj.symm.joined_subtype
  have hJ:=Bautin.same_count he
  have hb: (field (model r)).cycles.encard=(field (model p)).cycles.encard:=
    hJ
  have hc:=hb.trans (congrArg Prod.fst h.placed.2.2)
  refine ⟨hu.toVessel,⟨(evalu ..).symm.trans hu.zero,?_⟩,hj.target_mem,?_⟩
  · change 0<tr (model r) z*(-1)
    rw [mul_neg_one,←trace];exact neg_pos.mpr ht
  rw [model_field] at hc
  unfold Affine.sizes
  simp only [model_field,hi];exact Prod.ext hc hc

structure Band (v:Deck) (p:Params) (m:Plane):Prop extends Vessel p m where
  go:v.fit p
  high:0<v.L p
  prior:v.left<0
theorem Band.spot (h:Band v p m) (he:circle (model p,m)≤0):Beacon v p m:=
  ⟨h.toVessel,h.go,h.high,h.prior,sub_nonpos.mp (circle_eq p m ▸ he)⟩
theorem Alone.shade (h:Alone p m):circle (model p,m)<0:=by rw [circle_eq];exact sub_neg.mpr h.focus
structure Move (v:Deck) (g:ℝ→Params) (n:ℝ→Plane) (t:ℝ):Prop where
  band:Band v (g t) (n t)
  cont:ContinuousAt (fun u=>(model (g u),n u)) t
  calm:(∀ᶠu in 𝓝[<] t,Alone (g u) (n u))→¬Nonempty (Bautin.Sky.Flight (g t))
theorem Move.spot (h:Move v g n t) (hh:∀ᶠu in 𝓝[<] t,Alone (g u) (n u)):Beacon v (g t) (n t):=by
  apply h.band.spot
  exact le_of_tendsto ((circle_ct.continuousAt.comp h.cont).tendsto.mono_left nhdsWithin_le_nhds)
    (hh.mono fun _ h=>h.shade.le)
theorem walk (h:Alone (g s) (n s)) (he:∀u∈Icc s t,Move v g n u)
    (hs:∀u∈Icc s t,(g u).field.trace (n u)<0)
    (hf:∀u∈Ioc s t,Beacon v (g u) (n u)→¬neutral (model (g u))) (ht:s≤t):
    Alone (g t) (n t)∧JoinedIn U (model (g s)) (model (g t)):=by
  let Q:=fun u=>Alone (g u) (n u)∧JoinedIn U (model (g s)) (model (g u))
  refine Duets.forever (Q:=Q) ⟨h,JoinedIn.refl h.live⟩ ?_ ?_ t ⟨ht,le_rfl⟩
  · intro u hu hh
    have hp:∀ᶠr in 𝓝 u,circle (model (g r),n r)<0:=
      (circle_ct.continuousAt.comp (he u hu).cont).eventually_mem (Iio_mem_nhds hh.1.shade)
    filter_upwards [(he u hu).cont.fst.eventually (joined_close hh.1.live),hp] with r hr hR hv
    exact ⟨transfer hh.1 ((he r hv).band.spot hR.le) (hs r hv) hr,hh.2.trans hr⟩
  intro u hu hh
  have hb:=he u (Ioc_subset_Icc_self hu)
  have hc:∀ᶠv in 𝓝[<] u,Q v:=(show ∀ᶠv in 𝓝[<] u,v∈Ioo s u from Ioo_mem_nhdsLT hu.1).mono (fun v hv=>hh v ⟨hv.1.le,hv.2⟩)
  have hh:=hc.mono fun _ hv=>hv.1
  have k:=hb.spot hh
  have hs:=hs u (Ioc_subset_Icc_self hu)
  have hf:=k.regular (hf u hu k) hs.ne (hb.calm hh)
  have ha:∀ᶠv in 𝓝 u,JoinedIn U (model (g u)) (model (g v)):=hb.cont.fst.eventually (joined_close hf)
  obtain ⟨v,hh,hj⟩:=(hc.and (ha.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨transfer hh.1 k hs hj.symm,hh.2.trans hj.symm⟩
end Chambers.Skies.Median.Haven.Holly