import SkiesBirchCompact261
import SkiesBirchOpening261
import SkiesBirchTrack261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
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

open Coast Chambers.Affine
variable {w:Trine.Data}
structure Blaze (v:Deck) (p:Params):Prop where
  cool:Cool p
  act:v.Active p
  neg:grade p<0
namespace Blaze
variable (h:Blaze v p)
include h
theorem pin_ct:ContinuousAt (fun z:Patch=>v.pin (form z)) (code p):=
  (show Deck.Flow (fun _:Patch=>v) id (code p) from ⟨continuousAt_const,continuousAt_const,continuousAt_const,continuousAt_id⟩).pin_cont
    h.act.2.2.1.ne' h.cool.left
theorem right (hw:v.Installed p w):0<ell w:=by
  obtain ⟨u,hu,he⟩:=origin hw
  exact pos_of_mul_neg_right (he.symm.trans_lt h.neg) (neg_nonpos.mpr hu.le)
theorem glows (hw:v.Installed p w) (ha:((field w.f).nest w.q).Nonempty):Ember p:=
  ⟨h.cool.toRest,h.cool.angle,hw.quay.opens,h.neg,edge hw ha⟩
theorem near (g:Ember p):∀ᶠz:Patch in 𝓝 (code p),Blaze v (form z)→Ember (form z):=by
  obtain ⟨w,hw⟩:=h.act.install
  have hr:=g.outer hw
  have hs:=nest_lower' hr.few.1 w.q
  rw [←hw.pin_eq] at hs
  filter_upwards [h.pin_ct.eventually hs] with z hz he
  obtain ⟨r,hy⟩:=he.act.install
  change vel (v.pin (form z)).1 (v.pin (form z)).2=0→_ at hz
  rw [hy.pin_eq] at hz
  exact he.glows hy (encard_pos.mp ((show 0<(sizes w.f w.q).2 by rw [hr.few.2];exact zero_lt_one).trans_le (hz hy.h.zn.2.1)))
theorem goes (hg:¬Ember p) (hn:¬Nonempty (Bautin.Sky.Flight p)) (hw:v.Installed p w):Hopf.Clean w.f w.q:=by
  apply void_clean hw.h hw.weak _ (unharmed hw h.cool hn)
  intro G hG
  have ha:Wake w:=⟨G,hG,wraps hw.h hw.coast.ht G hG,hw.h.zn.2.1⟩
  have he:=Gust.heated_cycle hw.h hw.weak hw.south hw.m (h.right hw) ha
  exact hg (h.glows hw (encard_ne_zero.mp (he.2.trans_ne one_ne_zero)))
theorem ends (hg:¬Ember p) (hn:¬Nonempty (Bautin.Sky.Flight p)):
    ∀ᶠz:Patch in 𝓝 (code p),Blaze v (form z)→¬Ember (form z):=by
  obtain ⟨w,hw⟩:=h.act.install
  have hc:=h.goes hg hn hw
  obtain ⟨u,hu,he⟩:=first_mul hw.h hw.weak
  obtain ⟨R,hR,h₁⟩:=Hopf.weak_near hc.zero hc.trace hc.positive (he.trans_ne (mul_pos hu (h.right hw)).ne')
  have hs:=h₁.and (hc.capture hR)
  rw [←hw.pin_eq] at hs
  filter_upwards [h.pin_ct.eventually hs] with z hz he hh
  obtain ⟨r,hy⟩:=he.act.install
  rw [hy.pin_eq] at hz
  obtain ⟨u,hu⟩:=hh.cross
  obtain ⟨G,hG,_⟩:=hy.Wake_iff.mpr ⟨_,hu.periodic⟩
  have hk:=hz.2 G hG
  rw [hz.1 hy.h.zn.2.1 hy.weak] at hk;exact hk
end Blaze
end Chambers.Skies.Median.Haven.Birch