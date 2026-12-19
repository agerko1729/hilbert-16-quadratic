import AscendDuneSplashLight261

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

theorem fixed_fit {w:Shelf.Site} (he:w.1=(p.q,p.C)):fit p (bp (param w))=param w:=by
  have hq:(param w).q=p.q:=congrArg Prod.fst he
  have hC:(param w).C=p.C:=congrArg Prod.snd he
  unfold fit Ascend.base;rw [←hq,←hC]
theorem yields (h:Window 2 false f D (codeP p)) (hs:0<p.q):Fruit f p:=by
  by_contra hn
  have h₀:∀ᶠz in 𝓝 (bp p),¬Stays 2 false f (fit p z):=not_frequently.mp hn
  let v:=codeP p
  let g:=Loom.route D
  let w:=g v
  obtain ⟨r⟩:=road h.smooth h.axis
  have hv:Tendsto r.inv (𝓝 w) (𝓝 v):=by simpa only [r.origin] using r.smooth.continuousAt.tendsto
  have hc:Tendsto (bp ∘ param) (𝓝 v) (𝓝 (bp p)):=by
    simpa [v] using (base_cont (w:=codeP p) hs).tendsto
  have hk:∀ᶠz in 𝓝 w,ContinuousAt r.inv z ∧
      (z.2.2.2≠0→Touch 2 false f (r.inv z)→Rig 2 false (param (r.inv z))) ∧
      ¬Stays 2 false f (fit p (bp (param (r.inv z)))):=by
    filter_upwards [r.smooth.eventually_analyticAt,hv.eventually h.valid,r.value,(hc.comp hv).eventually h₀] with z hs ht he hn
    exact ⟨hs.continuousAt,fun hh=>ht.2 (he.trans_ne hh),hn⟩
  let F:=fun z=>put (key v) (D z)
  have hF:ContinuousAt F v:=by have hg:=h.smooth.continuousAt;unfold F put;fun_prop
  obtain ⟨R,hR,hK⟩:=Metric.mem_nhds_iff.mp hk
  have hb:=Metric.ball_mem_nhds w hR
  have ha:∀ᶠu in 𝓝 v,g u∈Metric.ball w R∧F u∈Metric.ball w R:=
    ((route_reg h.smooth).continuousAt.eventually_mem hb).and (hF.eventually_mem hb)
  obtain ⟨z,hz,⟨ha,hb⟩,he,hu,_⟩:=(h.seen.and_eventually (ha.and (r.same.and h.valid))).exists
  have hN:D z≠0:=fun hh=>hu hh hz.1
  let G:=Loom.path (g z) (F z)
  have hP {t:ℝ} (ht:t∈Icc 0 1):G t∈Metric.ball w R:=
    (convex_ball _ _) ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hY:∀t∈Icc 0 1,Stays 2 false f (param ((r.inv ∘ G) t)):=by
    apply Dune.follow (g:=r.inv ∘ G) (by simpa [G,g,he] using hz)
      (fun _ ht=>(hK (hP ht)).1.comp (path_reg _ _).continuousAt)
    intro t ht
    apply (hK (hP (Ioc_subset_Icc_self ht))).2.1
    change (1-t)*D z+t*D z≠0
    rwa [show (1-t)*D z+t*D z=D z by ring]
  have hq:(r.inv (F z)).1=(p.q,p.C):=congrArg Prod.fst (r.key_eq (F z))
  apply (hK hb).2.2
  rw [fixed_fit hq]
  simpa [G] using hY 1 ⟨zero_le_one,le_rfl⟩
theorem orchard (h:Jointly 2 f p m x):Fruit f p:=by
  obtain ⟨a⟩:=bend_scene h.toBend
  obtain ⟨k⟩:=fold h.toBend a
  exact yields (k.window h) h.side.left
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
