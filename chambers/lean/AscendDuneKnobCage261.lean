import AscendDuneKnobIsles261
import AscendDuneKnobCone261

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

namespace Knob
open scoped ContDiff
open FlatSheet (axis coords signs Mark)
open Shelf (grade label forcing)
variable (a:Mark p) (H:Signed (field (model p)) (vertex p)) {u:Point}
local notation "oP" => Joint.loc

local notation "htP"=>Ascend.height
variable {b:ℝ}{v:Point}
structure Cage (b:ℝ) (v u:Point):Prop extends Cone p b u v where
  left:p.A≤A u
  pos:0≤u.1
  nonneg:0≤htP p u.2
  unit:normGap a H u=0
theorem owns (j:Pointed f p i) (h:Isles a H u) (hK:Cage a H b (loc p 0) u):u=loc p 0:=by
  have ha:A u=p.A:=le_antisymm hK.low hK.left
  have hl:L p u=label p:=by
    have hh:=hK.step
    unfold B at hh
    rw [ha,show A (loc p 0)=p.A from rfl,sub_self] at hh
    exact le_antisymm hK.high (by rw [mul_zero,sub_zero,sub_zero] at hh;exact hh)
  have he:u.2.2.1=p.e:=by rw [←freeze p u,ha,hl,Shelf.label_force]
  have hg:grade (fit p u.2)=0:=by
    change Shelf.power p (A u) u.2.2.1=0
    rw [ha,he];exact (Shelf.grade_zero j.focus).mpr j.flat
  have h₀:u.1=0:=le_antisymm (le_of_not_gt fun hx=>(h.clear hx hK.nonneg hK.unit).ne hg) hK.pos
  have hB:=h.down h₀ hK.unit
  change u.2.2.2-ceiling p (A u) u.2.2.1=0 at hB
  rw [ha,he,j.focus.ceiling_eq] at hB
  exact Prod.ext h₀ (Prod.ext ha (Prod.ext he (sub_eq_zero.mp hB)))
theorem near_owns (j:Pointed f p i) (h:Isles a H u) (hA:A u≤2)
    (hc:∃ᶠz:Point×Point in 𝓝 (loc p 0,u),Cage a H b z.1 z.2):u=loc p 0:=by
  have hB:A (loc p 0)≤2:=j.box.radius.le
  have hD:Continuous (fun v:Point=>htP p v.2):=by unfold Ascend.height ceiling;fun_prop
  have hv {g f:Point×Point→ℝ} (ha:ContinuousAt g (loc p 0,u)) (hb:ContinuousAt f (loc p 0,u))
      (he:∀z,Cage a H b z.1 z.2→g z≤f z):g (loc p 0,u)≤f (loc p 0,u):=by
    by_contra! hn
    obtain ⟨z,hz,hG⟩:=(hc.and_eventually (hb.eventually_lt ha hn)).exists
    exact hG.not_ge (he _ hz)
  have ha:ContinuousAt (fun z:Point×Point=>A z.2) (loc p 0,u):=AC.continuousAt.comp continuousAt_snd
  have hH:ContinuousAt (fun z:Point×Point=>normGap a H z.2) (loc p 0,u):=
    h.smooth.continuousAt.comp_of_eq continuousAt_snd rfl
  refine owns a H j h (b:=b) ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact hv ha (AC.continuousAt.comp continuousAt_fst) (fun _ h=>h.low)
  · exact hv ((LC j hA).comp_of_eq continuousAt_snd rfl) ((LC j hB).comp_of_eq continuousAt_fst rfl) (fun _ h=>h.high)
  · exact hv ((BC j hB).comp_of_eq continuousAt_fst rfl) ((BC j hA).comp_of_eq continuousAt_snd rfl) (fun _ h=>h.step)
  · exact hv continuousAt_const ha (fun _ h=>h.left)
  · exact hv continuousAt_const continuousAt_snd.fst (fun _ h=>h.pos)
  · exact hv continuousAt_const (hD.continuousAt.comp continuousAt_snd) (fun _ h=>h.nonneg)
  exact le_antisymm (hv hH continuousAt_const (fun _ h=>h.unit.le)) (hv continuousAt_const hH (fun _ h=>h.unit.ge))

theorem cages (j:Pointed f p i) {S:Set Point} (hc:IsCompact S)
    (hS:∀u∈S,Isles a H u ∧ A u≤2) (ho:loc p 0∈_root_.interior S):
    ∀ᶠv in 𝓝 (loc p 0),∀u∈S,Cage a H b v u→u∈_root_.interior S:=by
  apply hc.eventually_forall_of_forall_eventually
  intro u hu
  by_cases he:u=loc p 0
  · rw [he]
    exact (continuousAt_snd.eventually_mem (isOpen_interior.mem_nhds ho)).mono (fun _ h _=>h)
  have hr:¬∃ᶠz:Point×Point in 𝓝 (loc p 0,u),Cage a H b z.1 z.2:=
    fun hh=>he (near_owns a H j (hS _ hu).1 (hS _ hu).2 hh)
  exact (not_frequently.mp hr).mono fun _ h hc=>(h hc).elim

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
