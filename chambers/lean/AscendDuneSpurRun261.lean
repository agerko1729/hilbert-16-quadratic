import AscendDuneSpurCover261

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

def shares (n:ℕ) (f:Coeff) (u:Point):=Jointly n f (paramP k u) (center k u) u.1
theorem arrived (he:i=1∨ i= -1) (hp:0<p.direction.A) (hu:Ok k i (go u t))
    (hh:∀ᶠs in 𝓝[<] t,shares k n f (go u s) ∧ Is k (go u s) ∧ i*k.turn (go u s)<0):
    ¬circuit (model (paramP k (go u t))) ∧ Touch n false f (codeP (paramP k (go u t))) :=by
  let g:=fun s=>paramP k (go u s)
  have hf:Touch n false f (codeP (g t)):=(touch_closed n false f).mem_of_tendsto
    ((path_code k hu.1).tendsto.mono_left nhdsWithin_le_nhds) (hh.mono fun _ hs=>hs.1.touch)
  refine ⟨?_,hf⟩
  rcases hu.2 with hz|⟨hz,hW⟩
  · exact hz
  obtain ⟨_,hB⟩:=hu.1.toRed.box hu.1.side hu.1.beta.le
  have hG:Good (g t):=box_good hB hu.1.side (hu.1.toRed.short hB)
  intro hc
  obtain ⟨U⟩:=(hu.1.side.circuit_emits hG.pure hc).resolve_left hz
  let d:=fun s=>vec k i (go u s)
  have hd:(d t).1≠0:=by
    change i*(k.pulse _).2.1≠0
    rw [first];rcases he with rfl|rfl <;> simp [hp.ne']
  have ht:Slow g d t:=⟨velocity k hu.1,(hu.1.step.motion (rayD _ _) rfl).2.continuousAt.snd,hd,
    hh.mono (fun _ hs=>⟨_,motion k hs.2.1 hp he hs.2.2⟩)⟩
  exact ht.passive U hu.1.side hW (hh.frequently.mono (fun _ hs=>⟨hs.1.toBend.good,hs.1.top⟩))

theorem along (he:i=1∨ i= -1) (hp:0<p.direction.A)
    (h₀:shares k n f u) (h:∀t∈Icc 0 T,Ok k i (go u t)) (hr:∀t∈Icc 0 T,i*k.turn (go u t)<0):
    ∀t∈Icc 0 T,shares k n f (go u t):=by
  have hB (t:ℝ) (ht:t∈Icc 0 T):Bend (paramP k (go u t)) (center k (go u t)) (go u t).1:=
    bent k (h _ ht).1 (by intro he;have hh:=hr _ ht;rw [he,mul_zero] at hh;exact hh.false)
  apply Duets.forever (Q:=fun t=>shares k n f (go u t)) (by simpa using h₀)
  · intro t ht hJ
    filter_upwards [(path_code k (h _ ht).1).eventually hJ.near] with s hs hS
    rw [Shelf.recover] at hs
    exact hs _ _ (hB s hS)
  intro t ht hJ
  have hz:=Ioc_subset_Icc_self ht
  obtain ⟨hc,hf⟩:=arrived k (n:=n) (f:=f) he hp (h _ hz) (by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    have hw:s∈Icc 0 T:=⟨hs.1.le,hs.2.le.trans ht.2⟩
    exact ⟨hJ _ (Ioo_subset_Ico_self hs),(h _ hw).1,hr _ hw⟩)
  exact ⟨hB t hz,hc,hf⟩

theorem summit (he:i=1∨ i= -1) (hp:0<p.direction.A) (hT:0<T)
    (h₀:shares k n f u) (h:∀t∈Icc 0 T,Ok k i (go u t)) (hr:∀t∈Ico 0 T,i*k.turn (go u t)<0):
    ¬circuit (model (paramP k (go u T))) ∧ Touch n false f (codeP (paramP k (go u T))) :=by
  apply arrived k he hp (h _ ⟨hT.le,le_rfl⟩)
  filter_upwards [Ioo_mem_nhdsLT hT] with s hs
  have hS:=along k (T:=s) he hp h₀ (fun t ht=>h _ ⟨ht.1,ht.2.trans hs.2.le⟩)
    (fun t ht=>hr _ ⟨ht.1,ht.2.trans_lt hs.2⟩)
  exact ⟨hS _ ⟨hs.1.le,le_rfl⟩,(h s (Ioo_subset_Icc_self hs)).1,hr s (Ioo_subset_Ico_self hs)⟩
end Wheel

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
