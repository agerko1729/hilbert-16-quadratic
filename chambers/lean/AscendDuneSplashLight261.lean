import AscendDuneSplashShade261
import AscendDuneSplashLane261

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

open Bautin.Sky (Canopy)
theorem Travel.light (h:Travel g d k a t) (w:Well (g t) m) (hu:∀u:Flight (g t),Press u k d)
    (hf:∃ᶠs in 𝓝[<] t,shadow (g s)):¬Nonempty (Flight (g t)):=by
  rintro ⟨u⟩
  obtain ⟨l,r,hr,M,hR⟩:=(hu u).save h.hold.ne
  have hv:∀ᶠs in 𝓝[<] t,∀ᶠv in 𝓝 (codeP (g s)),∀m,Well (param v) m→Pure (model (param v))→
    0<Flight.run (param v) (l.left (delta (g t) (param v) d) m.2) m.2:=
    (h.code.eventually (eventually_eventually_nhds.mpr (sharp (sky w.region) w l d))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hx,hv⟩:=(hf.and_eventually ((h.cone hr M).and hv)).exists
  have he:(g s).q=(g t).q:=h.hold.q s
  have hq:0<(param (codeP (g s))).q:=he.trans_gt w.region.left
  have hx:Splash.cone (g t) (param (codeP (g s))) d k r M:=by simpa
  obtain ⟨v,⟨ht,m,w,hp,hm⟩,hC,hV⟩:=(hs.and_eventually
    ((cone_near (base_cont hq) continuousAt_fst.snd hx).and hv)).exists
  obtain ⟨z,hz⟩:=hR (param v) w.region (ht.trans he) hC
  apply (hm z).not_gt
  apply (w.canopy_at z 0).mp
  rw [show launch m 0=m by simp [launch]]
  refine ⟨w.upper,?_⟩
  rw [Canopy.span_run,←evalu,w.zero,Prod.snd_zero,sub_zero,hz]
  exact hV m w hp
def Fruit (f:Coeff) (p:Params):=∃ᶠv in 𝓝 (bp p),Stays 2 false f (fit p v)
theorem Fruit.touch (h:Fruit f p):Touch 2 false f (codeP p):=by
  apply (map_reg p (bp p)).continuousAt.tendsto.frequently
  simpa [map,Fruit] using h
theorem Fruit.dark (h:Fruit f p) (ht:p.θ<0) (hp:0<p.A):shadow p ∧ shadow p.flipped:=by
  have hh:∃ᶠv in 𝓝 (bp p),Dark (fit p v) ∧ Dark (fit p v).flipped:=h.mono fun v hv=>shade hv.1 ht
  constructor
  · apply (map_reg p (bp p)).continuousAt.tendsto.frequently
    refine hh.mono fun v hv=>?_
    rw [map,Shelf.recover];exact ⟨rfl,hv.1⟩
  let F:=fun v=>codeP (fit p v).flipped
  have hA:0<(bp p).1:=hp
  have hF:ContinuousAt F (bp p):=by
    unfold F Shelf.code Ascend.height ceiling Ascend.base Params.flipped fit Params.t;dsimp
    fun_prop (disch:=positivity)
  apply hF.tendsto.frequently
  refine hh.mono fun v hv=>?_
  rw [show F v=codeP (fit p v).flipped from rfl,Shelf.recover];exact ⟨rfl,hv.2⟩
theorem Travel.clean {t:ℝ} (h:Travel g (step (g t) k) k a t) (w:Up (g t)) (hg:Good (g t)) (hk:0<k)
    (hf:∃ᶠs in 𝓝[<] t,Fruit f (g s) ∧ Up (g s)):¬circuit (model (g t)):=by
  have ht:=hf.mono fun _ hv=>hv.1.dark hv.2.angle hv.2.pos
  have hm:=hg.toSun.well w.angle hg.pure w.pos w.zero
  obtain ⟨m,hz,_⟩:=hg.back_well w.angle
  intro hn
  exact (w.side.circuit_emits hg.pure hn).elim
    (h.light hm (w.front hk) (ht.mono fun _ hv=>hv.1))
    ((h.flip w.pos).light hz (w.back hk) (ht.mono fun _ hv=>hv.2))
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
