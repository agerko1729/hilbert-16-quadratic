import SkiesHollyLand261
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

variable {d:ℝ}

def Rode (f:Coeff) (g:ℝ→Params) (n:ℝ→Plane) (t:ℝ):=Alone (g t) (n t)∧JoinedIn U f (Ash.out (model (g t)))
theorem follow (h:Rode f g n s) (he:∀u∈Icc s t,Move v g n u)
    (hs:∀u∈Icc s t,(g u).field.trace (n u)<0)
    (hf:∀u∈Ioc s t,(∀ᶠr in 𝓝[<] u,Rode f g n r)→¬neutral (model (g u))) (ht:s≤t):
    Rode f g n t:=by
  let Q:=Rode f g n
  refine Duets.forever (Q:=Q) h ?_ ?_ t ⟨ht,le_rfl⟩
  · intro u hu hh
    have hp:∀ᶠr in 𝓝 u,circle (model (g r),n r)<0:=
      (circle_ct.continuousAt.comp (he u hu).cont).eventually_mem (Iio_mem_nhds hh.1.shade)
    filter_upwards [(he u hu).cont.fst.eventually (joined_close hh.1.live),hp] with r hr hR hv
    exact ⟨transfer hh.1 ((he r hv).band.spot hR.le) (hs r hv) hr,hh.2.trans (Ash.out_join hr)⟩
  intro u hu hh
  have hb:=he u (Ioc_subset_Icc_self hu)
  have hc:∀ᶠv in 𝓝[<] u,Q v:=(show ∀ᶠv in 𝓝[<] u,v∈Ioo s u from Ioo_mem_nhdsLT hu.1).mono (fun v hv=>hh v ⟨hv.1.le,hv.2⟩)
  have hh:=hc.mono fun _ hv=>hv.1
  have k:=hb.spot hh
  have hs:=hs u (Ioc_subset_Icc_self hu)
  have hf:=k.regular (hf u hu hc) hs.ne (hb.calm hh)
  have ha:∀ᶠv in 𝓝 u,JoinedIn U (model (g u)) (model (g v)):=hb.cont.fst.eventually (joined_close hf)
  obtain ⟨v,hh,hj⟩:=(hc.and (ha.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨transfer hh.1 k hs hj.symm,hh.2.trans (Ash.out_join hj.symm)⟩
namespace Hill
variable (h:Hill v p m y d)
include h
theorem contact (ht:t∈Icc 0 (peak p d)) (hr:∀ᶠs in 𝓝[<] t,Rode f (climb p d) (guide p d) s)
    (hn:neutral (model (climb p d t))):∃x,Touch (climb p d t) (guide p d t) x∧Below (climb p d t) (guide p d t) x:=by
  obtain ⟨x,hx⟩:=((h.move ht).spot (hr.mono fun _ h=>h.1)).touch hn
  refine ⟨x,hx,hx.below h.ct.continuousAt h.dir.1 ?_⟩
  filter_upwards [hr] with s hs
  rw [climb_add];exact hs.1
theorem ended (hr:∀ᶠs in 𝓝[<] (peak p d),Rode f (climb p d) (guide p d) s):Aim f:=by
  have hp:peak p d∈Icc 0 (peak p d):=⟨h.height.le,le_rfl⟩
  have he:=h.move hp
  have hv:=(h.band hp).toVessel.flat h.top
  have hh:=hr.mono fun _ h=>h.1
  apply (h.band hp).land hv h.clean
  · intro hn
    obtain ⟨x,hx,hs⟩:=h.contact hp hr hn
    exact (hx.strong hs).ne hv
  · exact fun hc=>he.calm hh ((he.spot hh).offshore hc)
  exact mem_closure_of_tendsto (he.cont.tendsto.mono_left nhdsWithin_le_nhds) (hr.mono fun _ h=>⟨h.1.placed,h.2⟩)
theorem block (hj:JoinedIn U f (Ash.out (model p))) (hn:¬Aim f):
    ∃t∈Ioo 0 (peak p d),(∀ᶠs in 𝓝[<] t,Rode f (climb p d) (guide p d) s)∧
    ∃x,Touch (climb p d t) (guide p d t) x∧Below (climb p d t) (guide p d t) x:=by
  by_contra hc
  apply hn;apply h.ended
  filter_upwards [Ioo_mem_nhdsLT h.height] with t ht
  have hi:Rode f (climb p d) (guide p d) 0:=by rw [Rode,climb_zero,h.begin];exact ⟨h.one,hj⟩
  refine follow hi (fun u hu=>h.move ⟨hu.1,hu.2.trans ht.2.le⟩)
    (fun u hu=>h.sink ⟨hu.1,hu.2.trans_lt ht.2⟩) ?_ ht.1.le
  intro u hu he hh
  exact hc ⟨u,⟨hu.1,hu.2.trans_lt ht.2⟩,he,h.contact ⟨hu.1.le,hu.2.trans ht.2.le⟩ he hh⟩
end Hill
end Chambers.Skies.Median.Haven.Holly