import AscendDuneArchDown261
import AscendDuneArchLower261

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

namespace Wool

def Bud (f:Coeff) (p:Params):=Runs f p ∧ Nurture 1 false (codeP p)
def Along (g:ℝ→Params) (x:ℝ):=ContinuousAt (fun u=>codeP (g u)) x ∧ (codeP (g x)).2.2.2=0 ∧
      ContinuousAt (fun u=>Ascend.score (g u)) x
theorem Bud.near (h:Bud f p):∀ᶠw in 𝓝 (codeP p),w.2.2.2=0→Ascend.score (param w)<0→Bud f (param w):=by
  have hh:Weak (param (codeP p)):=by simpa using h.1.1.toWeak
  have hc:=eventually_eventually_nhds.mpr h.2
  filter_upwards [hh.near,h.1.1.touch.keep h.2,hc] with w hw hz hu he hs
  exact ⟨⟨⟨hw he,by simpa only [Shelf.record] using hz he⟩,hs⟩,by rw [Shelf.record];exact hu⟩
theorem Bud.advance (h:Bud f (g s)) (ht:s≤t) (ha:∀x∈Icc s t,Along g x)
    (hb:∀x∈Ioc s t,(∀u∈Ico s x,Bud f (g u))→Bud f (g x)):Bud f (g t):=by
  apply Duets.forever (Q:=fun t=>Bud f (g t)) h _ hb t ⟨ht,le_rfl⟩
  intro x hx hh
  filter_upwards [(ha _ hx).1.eventually hh.near,
    (ha _ hx).2.2.eventually_mem (Iio_mem_nhds hh.1.2)] with y hy hs hr
  rw [Shelf.recover] at hy
  exact hy (ha _ hr).2.1 hs
def Grows (f:Coeff) (g:ℝ→Params) (s t:ℝ):=∀u∈Ico s t,Bud f (g u)
theorem Grows.runs (h:Grows f g s t) (ht:s<t) (hu:Along g t) (hm:March (g t))
    (hp:Ascend.score (g t)<0→¬Nonempty (Flight (g t).flipped)):Runs f (g t):=by
  obtain ⟨hg,hl,he,hI⟩:=hm
  have hs:=cannot_cross hg he hI ht hu.1 hu.2.2 (fun y hy=>(h y hy).1)
  have hf:=Before.touch (fun y hy=>(h y hy).1.1) ht hu.1
  exact ⟨⟨⟨hg,hl,he,fun hc=>(hg.toSun.emits hg.pure hc).elim (dark (hg.rest he) hg hl hs hf) (hp hs)⟩,hf⟩,hs⟩
def Drop (g:ℝ→Params) (x:ℝ):=
  ∃a b,0≤a ∧ (Ascend.score (g x)<0→a≤ -squeeze (g x)) ∧ (a=0 ∨ Quiet (g x)) ∧
    Track g (-boost (g x) a) b x
theorem Bud.down (h:Bud f (g s)) (ht:s≤t) (ha:∀x∈Icc s t,Along g x)
    (hb:∀x∈Ioc s t,March (g x)∧Drop g x):Bud f (g t):=by
  apply h.advance ht ha
  intro x hx hh
  obtain ⟨hm,a,b,hv,he,hQ,hd⟩:=hb _ hx
  have hB:Before f g s x:=fun y hy=>(hh y hy).1.1
  have hW:=hm.1.rest hm.2.2.1
  have hr:=Grows.runs hh hx.1 (ha _ (Ioc_subset_Icc_self hx)) hm (fun hs=>by
    rcases hQ with rfl|hQ
    · exact hB.lower hx.1 hW hm.2.1 hd hs
    exact rear hW hm.2.1 hQ)
  refine ⟨hr,hr.1.blank ⟨hr.2,fun y hy=>?_⟩⟩
  exact falling_before ⟨hr.1,hr.2,hy⟩ hd hv (he hr.2) hx.1 (fun y hy=>(hh y hy).1)
theorem Bud.or_hook (h:Bud f (g s)) (ht:s≤t) (ha:∀x∈Icc s t,Along g x)
    (hb:∀x∈Ioc s t,Grows f g s x→March (g x)∧¬Nonempty (Flight (g x).flipped)):
    Bud f (g t) ∨ ∃x∈Ioc s t,Grows f g s x∧∃r,Hook f (g x) r:=by
  by_contra! hn
  apply hn.1
  apply h.advance ht ha
  intro x hx hh
  obtain ⟨hm,hP⟩:=hb _ hx hh
  have hr:=Grows.runs hh hx.1 (ha _ (Ioc_subset_Icc_self hx)) hm (fun _=>hP)
  exact ⟨hr,hr.1.blank ⟨hr.2,fun y hy=>hn.2 _ hx hh _ ⟨hr.1,hr.2,hy⟩⟩⟩
end Wool
end Arch

end Chambers.Ascend.Dune
