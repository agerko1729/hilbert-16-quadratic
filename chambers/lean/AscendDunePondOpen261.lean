import AscendDunePondMax261
import AscendDunePondSlit261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

namespace Pond
open Twig (Design Pole)
open Knit (stem Vars Graph frame)
open Squeeze (Sight)
local notation "DN"=>Knit.D
variable {u:Row}

def Coast (f:Coeff) (p:Params):=bud f p 0∧Fruit f p
theorem tray_open (h:Up p) (j:bud f p 0):
    ∃q,Up q ∧ ∀ᶠv in 𝓝 (codeP q),Up (param v)→Coast f (param v):=by
  obtain ⟨a⟩:=Twig.exists_design ⟨good_center h,h.pole,h.short.ne⟩
  obtain ⟨H⟩:=a.weak.zeroTrace.sectionFlow
  obtain ⟨s⟩:=Knit.solve (a.regular H)
  obtain ⟨k⟩:=tray s h f
  obtain ⟨v,hv,hK⟩:=((mem_closure_iff_frequently.mp j).and_eventually k.fits.eventually_nhds).exists
  obtain ⟨q,hS,he,hq,_⟩:=k.yield hK.self_of_nhds hv
  obtain ⟨m,hm⟩:=hv
  have hl:∀ᶠt in 𝓝 (markL q),∃z∈{u|k.Fits u},z∈land f ∧ pane z=t:=by
    rw [he]
    apply spreads hm
    rw [point];exact hK
  have ht:Tendsto (fun v:Shelf.Site=>(v,(0:ℝ))) (𝓝 (codeP q)) (𝓝 (pt q 0)):=continuousAt_id.prodMk continuousAt_const
  have hz:Tendsto (fun v:Shelf.Site=>pane (v,0)) (𝓝 (codeP q)) (𝓝 (markL q)):=by
    rw [←pane_pt q 0];exact (pane_core hq).tendsto.comp ht
  refine ⟨q,hq,?_⟩
  filter_upwards [hz.eventually hl,ht.eventually (mem_interior_iff_mem_nhds.mp hS)] with w hh hw hW
  obtain ⟨z,hF,hL,hp⟩:=hh
  obtain ⟨t,hT,ht,hh,hU,hV⟩:=k.yield hF hL
  have he:=k.uniqueP _ (interior_subset hT) _ hw (by simpa [pt] using hh) hW ((pane_pt t 0).trans (ht.trans hp))
  simp only [pt,Shelf.recover] at he
  exact he ▸ (show Coast f t from ⟨hU,hV⟩)
theorem bud_of (j:Destination f p):bud f p 0:=by
  apply isClosed_closure.mem_of_tendsto j.toBorder.path
  apply Eventually.of_forall
  intro n
  exact subset_closure (grow (j.data n))
theorem moves {q:Params} (h:Up q) {x:ℝ} (hx:-x∈Ioo (idx q) q.A):
    Travel (routeP q) (step (routeP q x) (gainC q (-x))) (gainC q (-x)) (time q (-x)) x:=by
  simpa only [routeP,neg_neg] using h.tracks (Ioo_subset_Icc_self hx) hx.1
theorem shoot (j:Destination f p):∃q,Up q ∧ Coast f q ∧ ¬circuit (model q):=by
  obtain ⟨q,h,hK⟩:=tray_open (inclined j) (bud_of j)
  have hc:Tendsto (fun t=>codeP (routeP q t)) (𝓝 (-q.A)) (𝓝 (codeP q)):=by
    have hv:=(h.tracks ⟨h.tall.le,le_rfl⟩ h.tall).code.tendsto
    simpa only [routeP,neg_neg,h.start] using hv
  have ho:∀ᶠt in 𝓝 (-q.A),Up (routeP q t)→Coast f (routeP q t):=by
    simpa only [Shelf.recover] using hc.eventually hK
  have hw:∀ᶠx in 𝓝[>] (-q.A),-x∈Ioo (idx q) q.A:=by
    filter_upwards [Ioo_mem_nhdsGT (neg_lt_neg h.tall)] with x hx
    constructor <;> linarith only [hx.1,hx.2]
  obtain ⟨x,hx,hv⟩:=(hw.and (ho.eventually_nhds.filter_mono nhdsWithin_le_nhds)).exists
  have hp:Up (routeP q x):=h.ascends (Ioo_subset_Icc_self hx) hx.1
  refine ⟨routeP q x,hp,hv.self_of_nhds hp,(moves h hx).clean (f:=f) hp (good_center hp)
    (h.gain (h.lowA.trans hx.1) hx.2.le) ?_⟩
  have hf:∀ᶠs in 𝓝 x,Fruit f (routeP q s)∧Up (routeP q s):=by
    filter_upwards [hv,(continuousAt_id.neg.eventually_mem (isOpen_Ioo.mem_nhds hx))] with t ht hI
    have he:=h.ascends (Ioo_subset_Icc_self hI) hI.1
    exact ⟨(ht he).2,he⟩
  exact (hf.filter_mono nhdsWithin_le_nhds).frequently
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
