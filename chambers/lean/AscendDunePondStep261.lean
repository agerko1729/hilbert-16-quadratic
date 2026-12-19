import AscendDunePondFlex261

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

variable {a:Scene p m}{k:Fold a x}(r:Road k.value (codeP p))

def markL (p:Params):Base:= (p.q,p.C,Shelf.label p)
def pane (w:Row):=markL (param w.1)
def levelS (p:Params):Set Row:={w|pane w=markL p}
theorem pane_pt (p:Params) (x:ℝ):pane (pt p x)=markL p:=by simp [pt,pane]
theorem starts (h:Bend p m x):∀ᶠu in 𝓝 (pt p x),u∈land f→u∈levelS p →
    Jointly 2 f (pointP r 1 0 (bp (param u.1),0)) (spot r 1 0 (bp (param u.1),0))
      (heightP r 1 0 (bp (param u.1),0)):=by
  have hp:Tendsto id (𝓝 (pt p x)) (𝓝 (codeP p,x)):=tendsto_id
  have ht:=hp.fst_nhds
  have hy:0<(a.mark (codeP p)).2:=a.point.symm ▸ h.edge.pos
  filter_upwards [hp.eventually (k.root h),ht.eventually r.same,hp.eventually ((a.reg h.good.toSun h.edge.ray h.edge.zero).1.eventually_analyticAt),
    hp.eventually k.unique,ht.eventually a.solved,ht.eventually (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy))]
    with z hh he hr hk hm hy ⟨v,hw⟩ hq
  have hq:z.1.1=(p.q,p.C):=congrArg (fun u:Base=>(u.1,u.2.1)) hq
  have hF:map p (bp (param z.1))=z.1:=by rw [map,fixed_fit hq,Shelf.record]
  have hh:k.value (map p (bp (param z.1)))=0:=by rw [hF];exact hh _ hw.toBend
  have he:Loom.routeP r 1 0 (bp (param z.1),0)=z.1:=by unfold Loom.routeP;rw [restart _ hh,hF];exact he
  have hG:=hw.toBend.good
  have hM:a.mark z.1=v:=hG.toSun.upper_eq hG.pure hw.edge.pos hw.edge.zero hy hm
  have ht:k.turn z.1=z.2:=by
    apply hk
    change AnalyticAt ℝ a.gap z at hr
    change a.slope z=0
    rw [←a.slope_eq hr.differentiableAt,hM];exact hw.flat
  rw [realize,spot,heightP,he,hM,ht];exact hw
def move (z:Base×ℝ):Row:=pt (pointP r 1 0 z) (heightP r 1 0 z)
theorem moved_to (h:Bend p m x):Tendsto (move r) (𝓝 (bp p,0)) (𝓝 (pt p x)):=by
  have ht:=((smooth (i:=1) (b:=0) r h).continuousAt.prodMk (range_reg (i:=1) (b:=0) r h).continuousAt).tendsto
  have he:move r=(fun z=>(Loom.routeP r 1 0 z,heightP r 1 0 z)):=by funext z;unfold move pt;rw [encode]
  rw [he]; simpa only [pt,heightP,initial r h,k.base] using ht
theorem ascend (h:Bend p m x) (hw:Sight p m) {S:Set Row} (hS:S∈𝓝 (pt p x))
    (hk:pt p x∈closure (land f ∩levelS p)):∃u∈land f ∩levelS p,u∈S∧p.A<(param u.1).A:=by
  obtain ⟨a⟩:=bend_scene h
  obtain ⟨k⟩:=fold h a
  obtain ⟨r⟩:=road (k.reg h) (k.passes h).ne'
  obtain ⟨T,hT,hW⟩:=Motion.duration ((ready r h hw).and ((moved_to r h).eventually hS))
  have hv:Tendsto (fun u:Row=>bp (param u.1)) (𝓝 (pt p x)) (𝓝 (bp p)):=by
    simpa [pt,Function.comp_def] using ((base_cont (w:=codeP p) h.side.left).tendsto.comp (continuousAt_fst (p:=pt p x)).tendsto)
  obtain ⟨z,hz,he,h₁,h₂⟩:=((mem_closure_iff_frequently.mp hk).and_eventually
    ((starts (f:=f) r h).and ((hv.eventually hW).and (hv.fst_nhds.eventually (Ioi_mem_nhds (sub_lt_self p.A hT)))))).exists
  let v:Base×ℝ:=(bp (param z.1),T)
  have hR:=ride r (he hz.1 hz.2) (fun t ht=>(h₁ _ ht).1) T ⟨hT.le,le_rfl⟩
  have hq:z.1.1=(p.q,p.C):=congrArg (fun u:Base=>(u.1,u.2.1)) hz.2
  refine ⟨move r v,⟨grow hR,?_⟩,(h₁ T ⟨hT.le,le_rfl⟩).2,?_⟩
  · change pane (pt _ _)=_
    rw [pane_pt]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change Shelf.label (pointP r 1 0 v)=Shelf.label p
    rw [moved,zero_mul,add_zero,show v.1=bp (param z.1) from rfl,fixed_fit hq]
    exact congrArg (fun u:Base=>u.2.2) hz.2
  change p.A<(pointP r 1 0 v).A
  rw [rises,one_mul]
  exact (sub_lt_iff_lt_add).mp h₂
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
