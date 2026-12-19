import AscendDuneGladeFacet261
import AscendDuneBraidWindow261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Arch.Arc.Loom
open Motion (col)
open Joint (loc)
variable {d:Base} {a:Scene p m}
theorem root (k:Fold a x) (h:Facet p m x):
    ∀ᶠv:Pair in 𝓝 (codeP p,x),∀m,Facet (param v.1) m v.2→k.value v.1=0:=by
  have hv:=a.reg h.toSun h.edge.ray h.edge.zero
  have he:0<(a.mark (codeP p)).2:=a.point.symm ▸ h.edge.pos
  filter_upwards [k.unique,hv.1.eventually_analyticAt,continuousAt_fst.eventually a.solved,
    continuousAt_fst.eventually (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds he))] with v hK hA hz hu b hB
  have ht:=hB.toGood
  have he:=ht.toSun.upper_eq ht.pure hu hz hB.edge.pos hB.edge.zero
  subst b
  have hh:=hK ((a.slope_eq hA.differentiableAt).symm.trans hB.flat)
  change Δ (param v.1) (a.mark v.1) (k.turn v.1)=0
  rw [hh]
  exact sub_eq_zero.mpr hB.edge.fix
theorem tangent (k:Fold a x) (h:Facet p m x) {g:ℝ→Base} {j:ℝ→ℝ} (hg:HasDerivAt g d t)
    (he:g t=base p) (hj:ContinuousAt j t) (hx:j t=x) (hs:∀ᶠy in 𝓝 t,∃m,Facet (fit p (g y)) m (j y)):
    col a.thread.val (0,d) (loc p x)=0:=by
  have hf:Tendsto (fun y=>(map p (g y),j y)) (𝓝 t) (𝓝 (codeP p,x)):=by
    have ht:ContinuousAt (fun y=>map p (g y)) t:=(map_reg p _).continuousAt.comp hg.continuousAt
    simpa [he,hx] using (ht.prodMk hj).tendsto
  have hv:(fun y=>k.value (map p (g y)))=ᶠ[𝓝 t] (fun _=>0):=by
    filter_upwards [hs,hf.eventually (root k h)] with y hy hK
    obtain ⟨m,hm⟩:=hy
    exact hK m (by simpa [Arch.Arc.Loom.map] using hm)
  exact (velocity k h hg he).unique ((hasDerivAt_const ..).congr_of_eventuallyEq hv)


theorem visible (h:Facet p m x) (a:Scene p m):
    ∀ᶠw in 𝓝 (codeP p),Good (param w)∧(param w).θ<0∧0<(a.mark w).2∧(param w).field.eval (a.mark w)=0:=by
  have hp:0<(codeP p).1.1:=h.left
  have hk:0<1-(codeP p).1.1:=h.toSun.k_pos
  have ht:ContinuousAt (fun v:Shelf.Site=>(param v).θ) (codeP p):=by
    unfold Params.θ Params.k Shelf.form;fun_prop (disch:=positivity)
  filter_upwards [Stream.Rill.Scene.visible a h.toGood h.edge.pos,
    ht.eventually_mem (Iio_mem_nhds (by simpa using h.angle))] with w hu hv
  exact ⟨hu.2.2,hv,hu.1,hu.2.1⟩
theorem Pin.back (h:Pin f p m x):∀ᶠw in 𝓝 (codeP p), (param w).R (param w).A<0∧LowerHard (param w):=by
  obtain ⟨_,k⟩:=h.toEdge.rail
  have hp:0<(codeP p).1.1:=h.left
  have hk:0<1-(codeP p).1.1:=h.toSun.k_pos
  have ha:0<(codeP p).2.1:=h.pos
  have hc:ContinuousAt (fun v:Shelf.Site=>Positive.correction (param v) 0) (codeP p):=by
    simp only [Positive.correction,Params.θ,Params.α,Params.β,Params.R,Params.xNull_eq,Params.k,Shelf.form,Params.t]
    fun_prop (disch:=positivity)
  have h₀:(codeP p).2.2.2<0:=(height_eq h.range).symm.trans_lt k.front
  filter_upwards [hc.eventually_mem (Iio_mem_nhds (by simpa using k.toCold.corner)),
    continuousAt_snd.snd.snd.eventually_mem (Iio_mem_nhds h₀),
    Shelf.valid (v:=codeP p) (by simpa using h.toSun.large h.angle) (by simpa using h.away)] with w hh he hw
  rw [←Shelf.height_form,←height_eq hw.1.hp] at he
  obtain ⟨_,j⟩:=Duets.cold hw.1 he.le hw.2 hh
  exact ⟨he,fun _ _=>j.back⟩
theorem nearby (k:Fold a x) (h:Facet p m x):
    ∀ᶠw in 𝓝 (codeP p),k.value w=0→Facet (param w) (a.mark w) (k.turn w):=by
  have hD:=a.reg h.toSun h.edge.ray h.edge.zero
  have hd:AnalyticAt ℝ a.second (codeP p,x):=Motion.col_reg (Motion.col_reg hD.1 ray) ray
  have he:a.second (codeP p,x)<0:=(a.second_here hD.1).symm.trans_lt h.bent
  have hh:Tendsto k.pair (𝓝 (codeP p)) (𝓝 (codeP p,x)):=by simpa using k.pair_reg.continuousAt.tendsto
  filter_upwards [hh.eventually hD.1.eventually_analyticAt,hh.eventually (hd.continuousAt.eventually_mem (Iio_mem_nhds he)),
    hh.eventually hD.2,k.critical,visible h a] with w hD he hr hn ⟨hG,hθ,hy,hE⟩ hz
  have hc:Cross (param w) (a.mark w) (k.turn w):=⟨hE,hy,hr,sub_eq_zero.mp hz⟩
  have hv:deriv (Δ (param w) (a.mark w)) (k.turn w)=0:=(a.slope_eq hD.differentiableAt).trans hn
  exact ⟨hG,hθ,hc,hv,(a.second_eq hD).trans_lt he⟩
theorem window (k:Fold a x) (h:Pin f p m x):Window 2 true f k.value (codeP p):=by
  refine ⟨h.touch,zero k h.facet,regular k h.facet,(passes k h.facet).ne',?_⟩
  have he:Still (param (codeP p)) (a.mark (codeP p)):=by simpa [a.point] using h.still
  filter_upwards [he.near a.smooth.continuousAt,h.back,nearby k h.facet,
    isolate k h,visible h.facet a] with w H hT hh hk ⟨hG,_,hy,hz⟩
  have ht:(param w).field.trace (a.mark w)<0:=hG.heat (b:=true) hy hz hT.1
  constructor
  · intro hg hr
    exact (Duets.regular_cross hr.live (hh hg).edge) (hh hg).flat
  intro hv hc
  have h₀:Hard (param w) (a.mark w):=by
    intro r hr hd
    apply hv
    change Δ (param w) (a.mark w) (k.turn w)=0
    rw [hk _ hr hd];exact sub_eq_zero.mpr hr.fix
  have hw:=hG.regular hy hz ht.ne (H hz).safe h₀ hT.2
  exact Good.known hG hy hz hc.rig hw ht
theorem Pin.near (h:Pin f p m x):
    ∀ᶠv:Pair in 𝓝 (codeP p,x),∀m,Facet (param v.1) m v.2 → Pin f (param v.1) m v.2:=by
  obtain ⟨a⟩:=scene h.toSun h.edge.pos h.edge.zero (good_det (enclosed_good h.edge.surrounds h.edge.zero))
  obtain ⟨k⟩:=fold h.facet a
  have he:Still (param (codeP p)) (a.mark (codeP p)):=by simpa [a.point] using h.still
  filter_upwards [root k h.facet,continuousAt_fst.eventually (window k h).walk,
    continuousAt_fst.eventually (he.near a.smooth.continuousAt),continuousAt_fst.eventually a.solved,continuousAt_fst.eventually h.back] with v hr hv hh he ht m hg
  exact ⟨⟨hg.toGood,hg.angle,hg.toGood.heat (b:=true) hg.edge.pos hg.edge.zero ht.1,hg.edge,hg.flat.ge⟩,(hh he).safe,hg.flat,by simpa using hv (hr m hg)⟩


end Glade

end Chambers.Ascend.Dune
