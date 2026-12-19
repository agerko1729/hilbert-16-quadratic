import SkiesLarchFewer261
open Set Filter Function
open scoped Topology
noncomputable section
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
variable {w:Data}
theorem opening (h:Outer (-1) w):∃(v:Deck)(p:Params),Sap v p∧v.Placed p w:=by
  have he:ell w<0:=by simpa using h.sign
  have hw:Wake w:=by
    obtain ⟨G,hG⟩:=encard_ne_zero.mp (h.few.2.trans_ne one_ne_zero)
    exact ⟨G,hG.1.1,hG.2.2,h.h.zn.2.1⟩
  have hn:=Gust.not_strict h.h h.zero he hw
  obtain ⟨_,hd,hc⟩:=Gust.weak_need h.h h.zero h.south hn
  obtain ⟨q,ho,k⟩:=Coast.high h.h (weak_turn h.h h.zero) hd
  have hb:=k.back_pos ho (seat_neg h.h h.zero.le hc.le)
  have ht:=arrived k ho h.zero hb
  have hs:=state ht
  obtain ⟨r,hr,hj⟩:=origin ht
  have hi:0<grade k.par:=hj.symm ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos hr) he
  have hv:Angle k.par∧k.par.θ≤k.par.β:=by
    rcases h.shear.lt_or_gt with hh|hh
    · have hx:=k.small_direction ho hh
      have ha:=Haven.necessary hx hs.pole hb (k.zero h.h.zn.2.1) k.top (mt (k.pull_expels ho) hn)
      have he:k.par.θ≤k.par.β:=by
        obtain ⟨x,hu⟩:=edge ht (encard_ne_zero.mp (h.few.2.trans_ne one_ne_zero))
        obtain ⟨d⟩:=FourCycles.Saddle.upper_twoArcs hu.L hs.pos hs.bank.ne'
          (fun t=>FourCycles.Confinement.upper_orbit hu.periodic hu.surrounds hu.zero hs.pos ⟨t,rfl⟩)
        exact (Haven.surplus hx hs.pole hs.away (d.paired hs.range)).le
      exact ⟨.inr ⟨hx.θ,ha.toIndex.2⟩,he⟩
    have hx: k.par.θ<0:=(k.larger (by simpa [ho] using hh)).theta
    exact ⟨.inl hx,(hx.trans hb).le⟩
  have hg:Grove k.deck k.par:=⟨⟨hs,width hs hv.2 ht.quay.opens⟩,proper ht,hv.1,hi⟩
  exact ⟨_,_,hg.of_few ht h.few h.safe,ht⟩
theorem Grove.pin_ct (h:Grove v p):ContinuousAt (fun z:Patch=>v.pin (form z)) (code p):=
  (show Deck.Flow (fun _:Patch=>v) id (code p) from ⟨continuousAt_const,continuousAt_const,continuousAt_const,continuousAt_id⟩).pin_cont
    h.proper.2.2.1.ne' h.tree.left
theorem outer_near {s:ℝ} (h:Outer s w):∀ᶠz in 𝓝 (w.f,w.q),vel z.1 z.2=0→tr z.1 z.2=0→Few z.1 z.2∧¬circuit z.1:=by
  have hr:=weak_turn h.h h.zero
  have ht:Hopf.SimpleMark w.f w.q:=⟨h.h.zn.2.1,h.h.marked.2.1.2,h.zero,h.h.regular_roots,h.h.chart.infty.1,h.safe,h.few.1,
    fun x hx hd he=>weak_unique h.h hr _ ⟨hx,hd,he⟩⟩
  obtain ⟨u,hu,he⟩:=first_mul h.h h.zero
  have hn:Hopf.first w.f w.q≠0:=he.trans_ne (mul_ne_zero hu.ne' (right_ne_zero_of_mul h.sign.ne'))
  obtain ⟨R,hR,ha⟩:=Hopf.weak_near ht.zero ht.trace ht.positive hn
  have hh:(field w.f).cycles.encard=1:=by
    rw [show (field w.f).cycles=(field w.f).nest w.q by
      ext G;exact ⟨fun hG=>⟨hG,(field_eval ..).trans ht.zero,wraps h.h hr _ hG.1⟩,fun h=>h.1⟩]
    exact h.few.2
  filter_upwards [ha,ht.capture hR,ht.upper hR,nest_lower' ht.hyperbolic w.q,
    continuousAt_fst.eventually (Limit.simple_no_circuit ht.simple ht.infinite h.safe)] with z hz hu hv hk hj hzero htr
  have hs:=hz hzero htr
  obtain ⟨g,hg,he⟩:=hu
  refine ⟨⟨Capture.nonneutral_of_hyperbolic ?_,le_antisymm ?_ (h.few.2.ge.trans (hk hzero))⟩,hj⟩
  · intro G hG
    rcases he G hG with hh|⟨i,rfl⟩
    · rw [hs] at hh;exact hh.elim
    exact hg i
  have hi:=hv.1
  rw [hs,encard_empty,add_zero,hh] at hi
  exact (encard_mono (show (field z.1).nest z.2⊆(field z.1).cycles from fun _ h=>h.1)).trans hi
theorem Sap.near (h:Sap v p):∀ᶠz:Patch in 𝓝 (code p), Grove v (form z)→Sap v (form z):=by
  obtain ⟨w,hw⟩:=h.proper.install
  have he:=outer_near (h.outer hw)
  rw [←hw.pin_eq] at he
  filter_upwards [h.toGrove.pin_ct.eventually he] with z hz hg
  obtain ⟨u,hu⟩:=hg.proper.install
  rw [hu.pin_eq] at hz
  obtain ⟨hf,hc⟩:=hz hu.h.zn.2.1 hu.weak
  exact hg.of_few hu hf hc
end Chambers.Skies.Median.Haven.Larch