import AscendDunePondDomain261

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

open FourCycles.Confinement (Signed)
variable {a:Design p} {H:Signed (field (model p)) (vertex p)}
variable (s:Graph (DN (a.gap H)) (stem p))

variable {s}
theorem Domain.hits (h:Domain s u) (hu:u∈land f):WellSet s u:=by
  obtain ⟨m,j⟩:=hu
  have hm:m=a.mark u.1:=h.good.toSun.upper_eq h.good.pure h.upper h.solved j.edge.pos j.edge.zero
  subst m
  have hw:=h.detect j.edge.ray.pos
  exact ⟨hw.1.mp j.edge,(hw.2 j.edge).mp j.flat⟩
theorem Domain.cluster (h:∀ᶠv in 𝓝 u,Domain s v) (hu:u∈closure (land f)):WellSet s u:=by
  have hd:=h.self_of_nhds
  have hr:=read_reg.continuousAt (x:=u)
  obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp hu
  have hh:∀ᶠn in atTop,WellSet s (v n):=(ht.eventually h).mono fun n hn=>hn.hits (hv n)
  have hX:ContinuousAt (fun z:Row=>Knit.rail s.Y (readP z).1) u:=hd.regular.comp (f:=fun z:Row=>(readP z).1) hr.fst
  have hY:ContinuousAt (fun z:Row=>Knit.raise s.Y (readP z).1) u:=hd.smooth.comp (f:=fun z:Row=>(readP z).1) hr.fst
  exact ⟨tendsto_nhds_unique (hY.tendsto.comp ht) (ht.fst_nhds.snd_nhds.snd_nhds.snd_nhds.congr'
    (hh.mono fun _ he=>he.1.symm)),tendsto_nhds_unique (hX.tendsto.comp ht) (tendsto_const_nhds.congr' (hh.mono fun _ he=>he.2.symm))⟩
theorem Domain.zero (h:Domain s u) (hu:WellSet s u) (hv:u.2=0):Up (param u.1):=by
  have hz:u.1.2.2.2=0:=by simpa [Knit.raise,readP,hv] using hu.1.symm
  let w:=h.good.sheet hz
  have he:s.Y (key u.1,0)=0:=by simpa [Knit.rail,readP,hv] using hu.2
  have hG:Design.pressure (key u.1)=0:=by
    rw [h.coeff,h.value,neg_eq_zero,mul_eq_zero] at he
    exact he.resolve_right h.positive.ne'
  unfold Design.pressure Design.base at hG
  rw [←hz,Knit.put_key,w.grade] at hG
  exact ⟨w,h.sign,hG.trans hz,h.lean⟩
theorem point (u:Row):pt (param u.1) u.2=u:=by simp [pt]
theorem Domain.strong (h:Domain s u) (hu:WellSet s u) (hx:0<u.2) (hj:u∈closure (land f)):
    Bend (param u.1) (a.mark u.1) u.2:=by
  let c:=param u.1
  let m:=a.mark u.1
  have hb:bud f c u.2:=by rwa [bud,point]
  have hr:=h.detect hx
  have he:Cross c m u.2:=hr.1.mpr hu.1
  have hd:deriv (Δ c m) u.2=0:=(hr.2 he).mpr hu.2
  have hw:=hb.cusp h.good h.solved h.upper (.inr hx)
  have hv:0<c.R c.A:=by
    apply (Course.height_nn h.good.toSun hb.touch).lt_of_ne
    intro hn
    have hp:c.α=0:=by unfold Params.α;rw [←hn];simp
    have ha:=h.good.rest hp
    have hz:m=vertex c:=h.good.toSun.upper_eq h.good.pure ha.pos ha.zero h.upper h.solved
    change Floor c m at hw
    rw [hz] at hw he
    exact hw.empty ha h.good h.sign _ he
  let j:Red c m u.2:=⟨he,hd.ge,h.good.heat (b:=false) h.upper h.solved hv⟩
  let w:=h.good.toSun.large h.sign
  exact ⟨j,w,h.good.away,hd,(hw.hot j w hd).ne'⟩
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
