import AscendDuneStitchBlock261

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

namespace Stitch
open Ends (Border)
local notation "bp"=>Ascend.base
local notation "turn"=>Channel.turn
local notation "duration"=>Channel.duration
variable {i :ℝ}

def Known (p:Params):Prop:=Good p ∧ p.θ<0 ∧ ∀m:Plane,0<m.2→p.field.eval m=0→Linen.Shield p m
theorem known (h:Good p) (ha:p.α=0) (hθ:p.θ<0) (hs:Ascend.score p<0):
    ∀ᶠv in 𝓝 (codeP p),Known (param v):=by
  have h₀:Good (param (codeP p)):=by simpa
  have hr:Rest (param (codeP p)):=by simpa using h.rest ha
  obtain ⟨a,ha,hA,hz,_⟩:=Shelf.branch (v:=codeP p) (b:=vertex (param (codeP p))) hr.left hr.pos hr.zero hr.positive
  have hs:=Linen.seed hr (by simpa) hA ha
  have hy:0<(a (codeP p)).2:=by rw [ha];exact hr.pos
  filter_upwards [h₀.near,hs,hz,hA.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy),
    (Arch.steady hr.toSun).1.eventually_mem (Iio_mem_nhds (by simpa using hθ))] with v h₀ hs hz hy hθ
  exact ⟨h₀,hθ,fun m hm he=>(h₀.toSun.upper_eq h₀.pure hy hz hm he).symm ▸ hs⟩

def depart (v:Shelf.Site×ℝ):=codeP (turn (param v.1) v.2)
theorem regular (p:Params) (hq:0<p.q):ContinuousAt depart (codeP p,0):=by
  unfold depart Shelf.code Channel.turn Shelf.form Ascend.height Ascend.base Ascend.ceiling Params.t
  dsimp;fun_prop (disch:=positivity)

theorem stretch (h:Sun p) (ha:p.α=0) {P:Params→Prop} (hs:∀ᶠv in 𝓝 (codeP p),P (param v)):
    ∀ᶠv in 𝓝 (codeP p),∀t∈Icc 0 (duration (param v)),P (turn (param v) t):=by
  have he:depart (codeP p,0)=codeP p:=by simp [depart]
  have hh:∀ᶠz:Shelf.Site×ℝ in 𝓝 (codeP p,0),P (turn (param z.1) z.2):=by
    rw [←he] at hs
    exact ((regular p h.left).eventually hs).mono fun _ hu=>by simpa [depart] using hu
  obtain ⟨T,hT,hG⟩:=Motion.duration hh
  have hq:0<(codeP p).1.1:=h.left
  have hA:0<(codeP p).2.1:=h.pos
  have hc:ContinuousAt (fun v:Shelf.Site=>duration (param v)) (codeP p):=by
    unfold Channel.duration Shelf.form Params.R Params.xNull;dsimp;fun_prop (disch:=positivity)
  have hd:duration (param (codeP p))<T:=by
    rw [Shelf.recover,Channel.duration,Stream.start h,ha,neg_zero,zero_mul,zero_div]
    exact hT
  filter_upwards [hG,hc.eventually_mem (Iio_mem_nhds hd)] with v hv ht t hP
  exact hv _ ⟨hP.1,hP.2.trans ht.le⟩

theorem ride (h:Stays 1 false f p) (hk:∀t∈Icc 0 (duration p),Known (turn p t)):
    Balance.Home false f:=by
  obtain ⟨m,z,hh⟩:=h.1
  have hr:=Channel.duration_pos hh
  have hθ:p.θ<0:=by simpa using (hk _ ⟨le_rfl,hr.le⟩).2.1
  have hs:Stays 1 false f (turn p 0):=by simpa
  have hd {t:ℝ} (hu:t∈Ioc 0 (duration p)) (hp:MotionEnds.Before 1 false f (turn p) 0 t):
      Drag f (turn p t):=by
    have hg:=(hk _ (Ioc_subset_Icc_self hu)).1
    obtain ⟨hU,hV⟩:=Channel.pressure hh.toSun hu.1
    have hc:¬circuit (model (turn p t)):=fun e=>
      (hg.toSun.emits hg.pure e).elim (hh.toGlass.cool hh.falls hU) (hh.heat_back hθ hV)
    exact ⟨hg,hθ,hp.touch hu.1 (Channel.steady p).continuousAt,hc,Channel.steady_back hg hp hu.1⟩
  rcases MotionEnds.either (t:=duration p) hs (fun _ _=>(Channel.steady p).continuousAt) with hp|⟨r,hR,hp,hv⟩
  · exact (Near.of_drag (hd ⟨hr,le_rfl⟩ hp) (Channel.arrives hh.toSun)).home
  obtain ⟨m,x,hu⟩:=(hd (Ioo_subset_Ioc_self hR) hp).hitch (Channel.active hh.toSun hR.2) hv
  obtain ⟨L,hL,hN⟩:=(hk r (Ioo_subset_Icc_self hR)).2.2 _ hu.edge.pos hu.edge.zero hu.hot _ hu.edge hu.flat
  obtain ⟨v,hV,hW⟩:=((show ∀ᶠv in 𝓝[>] (0:ℝ),v∈Ioo 0 r from Ioo_mem_nhdsGT hR.1).and
    (block (f:=f) hu.toGood hu.edge hu.flat hL hN)).exists
  rw [up] at hW
  exact (hW (hp _ ⟨(sub_pos.mpr hV.2).le,sub_lt_self _ hV.1⟩)).elim

theorem low (h:Good p) (ha:p.α=0) (hθ:p.θ<0) (hs:Ascend.score p<0) (ht:Touch 1 false f (codeP p)):Balance.Home false f:=by
  obtain ⟨v,hv,hg⟩:=(ht.and_eventually (stretch h.toSun ha (known h ha hθ hs))).exists
  exact ride hv hg

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
