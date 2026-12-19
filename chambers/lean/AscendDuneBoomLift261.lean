import AscendDuneBoomJet261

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

theorem compact_jet {v:Base} (w:LargerSide p) (hv:v∈closure (jet p)) (h:FullBox (fit p v) b):
    Good (fit p v):=by
  let c:=fit p v
  have ha:0<v.1:=h.basic.1
  have hg:LargerSide c:=larger_fit w ha
  obtain ⟨r,hr,ht⟩:=mem_closure_iff_seq_limit.mp hv
  choose z x hz using fun t=>glow (hr t).2.2.1
  obtain ⟨a,φ,hφ,hZ⟩:=mark_subseq ht hg.infinity (fun n=>(hz n).edge.zero)
  have hV:Tendsto (r ∘ φ) atTop (𝓝 (bp c)):=ht.comp hφ.tendsto_atTop
  exact box_good h hg (projection (r:=x ∘ φ) h hg hV hZ
    (fun n=>larger_fit w (jet_sub p (hr (φ n))).1)
    (fun n=>(jet_sub p (hr (φ n))).2.2.1) (fun n=>hz (φ n))).1
theorem jet_heat {j:ℝ} (h:Sun p) (he:p.j<j):
    Heat p (fit p (p.A,p.e,j)) ∧ Heat p.flipped (fit p (p.A,p.e,j)).flipped:=by
  refine ⟨⟨rfl,rfl,?_⟩,⟨rfl,rfl,?_⟩⟩
  · intro y _;dsimp [fit];linarith only [he]
  intro y _;dsimp [fit,Params.flipped];have ha:=h.pos;field_simp;linarith only [he]
theorem lifts (h:Rig 2 false p) (ht:p.θ<0):∃c m x,Pairing (model p) c m x:=by
  have w:=h.sun.large ht
  obtain ⟨⟨a,e,j⟩,hv,ha,he,hj,⟨_,hb⟩,hh,hr⟩:=jet_max w h
  change a=p.A at ha
  change e=p.e at he
  subst a;subst e
  change p.j<j at hj
  let c:=fit p (p.A,p.e,j)
  have hg:Good c:=compact_jet w hv hb
  obtain ⟨m,z,h⟩:=h
  have he:0<c.R c.A:=by
    have hm:=Dune.Course.height_pos h
    unfold Params.R at hm ⊢
    dsimp [c,fit,Params.xNull,Params.t,Params.k] at hm ⊢
    linarith only [hm,hj]
  obtain ⟨h₁,h₂⟩:=jet_heat h.toSun hj
  have hc:¬circuit (model c):=fun hn=>(hg.toSun.emits hg.pure hn).elim
    (h.toGlass.heat_up ht h.rises₂ h₁) (h.heat_back ht h₂)
  have hl:LowerHard c:=fun _ _ hg hz he hs=>hb.back hg hz he hs
  refine ⟨c,?_⟩
  by_contra! hK
  exact hr (Channel.coax hg ht he hc (fun m _ _ hm x hx hf=>
    hK m x ⟨⟨hx,hf.ge,hm⟩,hg.toSun.large ht,hg.away,hf,hc,hh⟩) hl hh)

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
