import AscendDunePondPure261
import AscendDuneTwigSpread261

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

structure Clear (f:Coeff) (p:Params):Prop extends Up p where
  touch:Touch 2 false f (codeP p)
  safe:¬circuit (model p)
theorem Clear.valid (h:Clear f p):Twig.Field p false:=
  ⟨⟨good_center h.toUp,h.pole,h.short.ne⟩,h.score,by simpa [sign] using sub_pos.mpr h.short,
    clean h.toUp h.safe h.touch⟩
theorem Clear.fruit (h:Clear f p):Fruit f p:=by
  have hc:Tendsto (bp ∘ param) (𝓝 (codeP p)) (𝓝 (bp p)):=by
    simpa using (base_cont (w:=codeP p) h.left).tendsto
  apply hc.frequently
  exact (h.valid.stays h.touch).mono (fun w hw=>by rw [Function.comp_apply,fixed_fit hw.1];exact hw.2)
theorem Clear.near (h:Clear f p):∀ᶠv in 𝓝 (codeP p),Up (param v)→Clear f (param v):=by
  have hc:=Limit.simple_no_circuit h.valid.clean.simple h.valid.clean.infinite h.safe
  have hw:Tendsto (model ∘ param) (𝓝 (codeP p)) (𝓝 (model p)):=by
    simpa [Function.comp_def] using (Shelf.works (v:=codeP p) h.left).tendsto
  filter_upwards [h.valid.bush h.touch,hw.eventually hc] with v hv he hs
  have hz:v.2.2.2=0:=by simpa using hs.toRest.level
  exact ⟨hs,by simpa using hv hz hs.grade,he⟩
theorem steady (h:Up p) (hx:-x∈I p):ContinuousAt (fun t=>codeP (routeP p t)) x:=by
  have hy:=h.lowA.trans_le hx.1
  have hB:ContinuousAt (fun t=>beta p (-t)) x:=
    (h.betaD hy hx.2).continuousAt.comp (f:=fun t=>-t) continuousAt_id.neg
  have hC:ContinuousAt (fun t=>(route p (-t)).C) x:=
    (h.CD hx).continuousAt.comp (f:=fun t=>-t) continuousAt_id.neg
  have he:(fun t=>codeP (routeP p t))=(fun t=>(((p.q,(route p (-t)).C),-t,
    ((route p (-t)).C+(1+p.q)*p.t^2)*(1- -t)-beta p (-t),0):Shelf.Site)):=by
    funext t;rw [routeP,route,Arch.recorded];rfl
  rw [he]
  exact (continuousAt_const.prodMk hC).prodMk (continuousAt_id.neg.prodMk
    ((((hC.add continuousAt_const).mul (continuousAt_const.sub continuousAt_id.neg)).sub hB).prodMk continuousAt_const))
theorem Clear.move (h:Clear f p) (hx:x∈Ico (-p.A) (-(idx p))):Clear f (routeP p x):=by
  have hz:Clear f (routeP p (-p.A)):=by simpa only [routeP,neg_neg,h.toUp.start]
  have hb {y:ℝ} (hy:y∈Icc (-p.A) x):-y∈I p:=⟨by linarith only [hx.2,hy.2],by linarith only [hy.1]⟩
  have hl {y:ℝ} (hy:y∈Icc (-p.A) x):idx p< -y:=by linarith only [hx.2,hy.2]
  have hu {y:ℝ} (hy:y∈Icc (-p.A) x):Up (routeP p y):=h.toUp.ascends (hb hy) (hl hy)
  have he:∀t∈Icc (-p.A) x,Clear f (routeP p t):=by
    apply Duets.forever (Q:=fun t=>Clear f (routeP p t)) hz
    · intro y hy hh
      filter_upwards [(steady h.toUp (hb hy)).eventually hh.near] with t ht hT
      rw [Shelf.recover] at ht
      exact ht (hu hT)
    intro y hy hh
    have hk:=Ioc_subset_Icc_self hy
    have hv:∀ᶠs in 𝓝[<] y,Clear f (routeP p s):=by
      filter_upwards [Ioo_mem_nhdsLT hy.1] with s hs
      exact hh s (Ioo_subset_Ico_self hs)
    have hg:=moves h.toUp (x:=y) ⟨hl hk,by linarith only [hy.1]⟩
    refine ⟨hu hk,(touch_closed _ _ _).mem_of_tendsto (hg.code.tendsto.mono_left nhdsWithin_le_nhds)
      (hv.mono (fun _ h=>h.touch)),?_⟩
    exact hg.clean (f:=f) (hu hk) (good_center (hu hk)) (h.toUp.gain (h.toUp.lowA.trans (hl hk)) (hb hk).2)
      (hv.frequently.mono fun _ hv=>⟨hv.fruit,hv.toUp⟩)
  exact he x ⟨hx.1,le_rfl⟩
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
