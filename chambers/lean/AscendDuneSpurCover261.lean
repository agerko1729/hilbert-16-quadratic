import AscendDuneSpurWheel261
import AscendDuneSpurEase261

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

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

variable {i l:ℝ}
namespace Wheel
open Spur.Frame (ray₀ rayD)
local notation "go" => Frame.ray

variable (k:Sheet a x l) {u:Point}

def Ok (i:ℝ) (u:Point):Prop:=Is k u ∧ Permit (paramP k u) (vec k i u)

theorem code {u:Point} (hd:ContinuousAt k.pass u):ContinuousAt (fun v=>codeP (paramP k v)) u:=
  (map_reg p _).continuousAt.comp hd.snd
theorem velocity (hi:Is k (go u t)):ContinuousAt (fun s=>vec k i (go u s)) t:=
  (continuousAt_const (y:=i)).smul ((adj_reg (d:=tiltD p l) hi.step.smooth hi.step.light).continuousAt.comp (f:=k.pass ∘ go u) (x:=t)
    (hi.step.motion (rayD _ _) rfl).2.continuousAt).snd
theorem path_code (hi:Is k (go u t)):ContinuousAt (fun s=>codeP (paramP k (go u s))) t:=
  (map_reg p _).continuousAt.comp (hi.step.motion (rayD _ _) rfl).2.continuousAt.snd

theorem motion (hi:Is k (go u t)) (hp:0<p.direction.A) (he:i=1∨ i= -1)
    (hd:i*k.turn (go u t)<0):
    Track (fun s=>paramP k (go u s)) (vec k i (go u t)) (i*k.rate (go u t)) t:=by
  let v:=go u t
  have ha:0< i*k.rate v:=by
    unfold Frame.rate;rw [←mul_div_assoc,mul_neg]
    exact div_pos (neg_pos.mpr hd) hi.step.size
  have hb:(vec k i v).1≠0:=by
    change i*(k.pulse v).2.1≠0
    rw [first];rcases he with rfl|rfl <;> simp [hp.ne']
  have hw:(k.vel v).2=(i*k.rate v) • vec k i v:=by
    rcases he with rfl|rfl <;> simp [Frame.vel,vec,rad]
  have h₀:HasDerivAt (fun s=>(k.pass (go u s)).2) (k.vel v).2 t:=(hi.step.motion (rayD _ _) rfl).2.snd
  have hh:=h₀.congr_deriv hw
  exact ⟨fun _=>rfl,fun _=>rfl,hb,ha,hh.fst,hh.snd.fst,hh.snd.snd⟩

theorem choose (j:Tip p m x) (a:Scene p m) (h:Good p) (hT:Touch 1 false f (codeP p))
    (he:i=1∨ i= -1):
    ∃l,∃k:Sheet a x l,(0<l∨sunken p≤p.e) ∧ ∀ᶠu in 𝓝 (loc p x),Ok k i u:=by
  by_cases hc:circuit (model p)
  swap
  · obtain ⟨l,hl,hW⟩:=(eventually_mem_nhdsWithin.and ((j.wiggle a.thread).filter_mono
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
    obtain ⟨k⟩:=exists_wheel j hW
    have hC:=Limit.simple_no_circuit (fun _ hh=>(h.pure _ hh).ne') j.side.infinity hc
    have hg:∀ᶠv in 𝓝 (bp p),¬circuit (model (fit p v)):=
      ((fit_cont p).continuousAt (x:=bp p)).eventually (p:=fun f=>¬circuit f) hC
    refine ⟨l,k,.inl hl,?_⟩
    filter_upwards [valid k j hW,(tends k j).snd_nhds.eventually hg] with u hv hP
    exact ⟨hv,.inl hP⟩
  have hx:=inactive j.toRed j.side h j.flat hT j.second.le
  obtain ⟨v⟩:=(j.side.circuit_emits h.pure hc).resolve_left hx
  obtain ⟨l,hW,ho⟩:=j.unlock a.thread v he
  obtain ⟨k⟩:=exists_wheel j hW
  refine ⟨l,k,.inr (Wall.force j.side (j.toRed.box j.side j.beta.le).choose_spec v j.toRed).2,?_⟩
  have hf:=tends k j
  have ha:Tendsto (vec k i) (𝓝 (loc p x)) (𝓝 (i • (adj a.thread.val (tiltD p l) (loc p x)).2)):=
    tendsto_const_nhds.smul (((adj_reg (j.reg _) (j.light _)).continuousAt.tendsto.comp hf).snd_nhds)
  filter_upwards [valid k j hW,hf.snd_nhds.eventually (Wall.no_front v j.side j.toRed j.flat),
    (hf.snd_nhds.prodMk_nhds ha).eventually (Wall.Opens.near j.side ho)] with u hv hg hO
  exact ⟨hv,.inr ⟨hg,hO⟩⟩
end Wheel

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
