import SkiesLarchDraw261
import AscendDuneArcBurst261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
variable {w:Data} {p:Pole w} (h:p.Shore)
include h
theorem pull_strict (ho:p.σ=1) (he:Fence.Strict h.par.field (h.val w.q)):Sct.Expels (field w.f) w.q:=by
  have hg:h.T<0:=by simpa [ho] using h.clock
  have ha:h.ray.change.scale<0:=inv_neg''.mpr hg
  have hb:Sct.Expels p.c.field p.center:=by
    intro G hG P x hP
    obtain ⟨Q,hQ,hh⟩:=h.ray.change.returnAt hP h.ray_smooth
    have hm:deriv Q x<1:=he _ (FourCycles.Conjugacy.surrounds_map _ hG) _ _ hQ
    obtain ⟨_,hj⟩:=hh.resolve_left (fun hz=>ha.not_gt hz.1)
    simpa [hj] using mul_lt_mul_of_pos_left hm hP.deriv_pos
  unfold c at hb;rw [←Tests.spec] at hb
  exact Sct.Expels.pull (p.frame h.h).conjugacy zero_lt_one h.smooth hb

end Chambers.Skies.Median.Pole.Shore
namespace Chambers.Skies.Median.Haven.Larch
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

open Chambers.Affine Trine Coast
open Dune.Arch (Falling)
variable {w:Data}
theorem expel (h:v.Placed p w) (hf:Falling p (vertex p)):Sct.Expels (field w.f) w.q:=by
  apply h.coast.pull_strict rfl
  rw [(h.coast.position h.weak).2,h.coincide]
  intro G hG P x hP
  obtain ⟨u,hu,he⟩:=Dune.Arch.Arc.seat (state h).zero h.quay.A hP hG
  exact sub_neg.mp (he.symm.trans_lt (hf _ hu))
theorem few (h:w.Roots) (ht:Turns w) (he:Sct.Expels (field w.f) w.q)
    (hc:∃G,(field w.f).PeriodicOrbit G):Few w.f w.q:=by
  obtain ⟨G,hG⟩:=hc
  have hz:=wraps h ht
  have hn:=he.clean.no_neutral hz
  exact few_of h ⟨_,Return.orbit_isolated hn hG,(field_eval ..).trans h.zn.2.1,hz G hG⟩
    one_ne_zero (fun G P x hP=>mul_pos zero_lt_one (sub_pos.mpr (he _ (hz _ hP.periodic) _ _ hP)))
theorem clear (h:v.Placed p w) (ht:p.θ<0) (hc:Vale.Core p (vertex p) y):¬circuit w.f:=by
  have hv:=weak_limit h.h h.weak
  have ha:=hv.eventually (drawn h hc)
  have hb:0<w.f 4:=(Birch.read_data h.h).2.1.symm ▸ positive h ht
  have hm:=hv.eventually ((continuous_apply (4:Fin 12)).continuousAt.eventually_const_lt hb)
  have hl:Continuous (fun f:Coeff=>tr f w.q^2-4*det f w.q):=by
    have hT:Continuous (fun z:Coeff×Plane=>tr z.1 z.2^2-4*det z.1 z.2):=
      (Zeros.tr_continuous.pow 2).sub (continuous_const.mul Zeros.det_continuous)
    exact hT.comp (continuous_id.prodMk continuous_const)
  have hi:=hv.eventually (hl.continuousAt.eventually_lt_const (sub_neg.mpr h.coast.ht))
  obtain ⟨t,ht,he,hm,hi⟩:=((show ∀ᶠt in 𝓝[<] (0:ℝ),t<0 from self_mem_nhdsWithin).and ((ha.and (hm.and hi)).filter_mono nhdsWithin_le_nhds)).exists
  have hu:=at_roots h.h t
  have hd:=at_neg h.h ht
  have hh:=he hu.zn.2.1 (mul_pos_of_neg_of_neg neg_one_lt_zero hd)
  have hi:Turns (atRate w t):=sub_neg.mp hi
  exact unknotted h.h h.weak h.south ht.ne (few hu hi (Coast.sink hu hd ((Birch.read_data hu).2.1 ▸ hm)) hh)
end Chambers.Skies.Median.Haven.Larch