import AscendDuneKnobPress261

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
variable {a H}{b:ℝ}{S:Set Point}{v:Point}
local notation "coreS"=>_root_.interior

variable {m:Plane} {c:Scene (fit p u.2) m} {k:Fold c u.1} (r:Road k.value (codeP (fit p u.2)))
theorem gate (hG:Guide (E:=E) a H b u) (hV:∀ᶠv in 𝓝 u,Isles a H v) (h:Bend (fit p u.2) m u.1):
    ∃s:ℝ,(s=0∨(s= -b∧E<L p u))∧ ∀ᶠz in 𝓝 (u.2,0),permit (pointP r (-1) s z) (velocity r (-1) s z) s:=by
  let w:=fit p u.2
  by_cases he:circuit (model w)
  swap
  · have hc:=Limit.simple_no_circuit (fun _ hh=>(h.good.pure _ hh).ne') h.side.infinity he
    have hg:∀ᶠv in 𝓝 (bp w),¬circuit (model (fit w v)):= ((fit_cont w).continuousAt (x:=bp w)).eventually (p:=fun f=>¬circuit f) hc
    refine ⟨0,.inl rfl,?_⟩
    exact ((movement r h).eventually hg).mono (fun _ h=>.inl h)
  rcases h.side.circuit_emits h.good.pure he with ⟨⟨u⟩⟩|⟨⟨U⟩⟩
  · refine ⟨0,.inl rfl,?_⟩
    exact ((movement r h).eventually (Wall.no_back u h.side h.toRed h.flat)).mono (fun _ h=>.inr (.inr ⟨h,rfl⟩))
  obtain ⟨_,hB⟩:=h.toRed.box h.side h.beta.le
  have hb:Wall.Opens w (velocity r (-1) (-b) (bp w,0)):=by
    rw [course_seed r h (by norm_num : (-1:ℝ)≠0)]
    exact openP hG hV h c.thread U
  have hf:=movement r (i:= -1) (b:= -b) h
  refine ⟨-b,.inr ⟨rfl,hG.floor (Wall.force h.side hB U h.toRed).2⟩,?_⟩
  filter_upwards [hf.eventually (Wall.no_front U h.side h.toRed h.flat),
    (hf.prodMk_nhds (vel_reg r h).tendsto).eventually (Wall.Opens.near h.side hb)] with z hz hU
  exact .inr (.inl ⟨hz,hU⟩)

def advance (s:ℝ) (z:Base×ℝ):Point:=(heightP r (-1) s z,action r (-1) s z)
theorem move (s:ℝ) (h:Bend (fit p u.2) m u.1):Tendsto (advance r s) (𝓝 (u.2,0)) (𝓝 u):=by
  have hz:heightP r (-1) s (bp (fit p u.2),0)=u.1:=by rw [heightP,initial r h,k.base]
  have he:advance r s (u.2,0)=u:=Prod.ext hz (acts r h)
  have ht:ContinuousAt (advance r s) (u.2,0):=(range_reg r h).continuousAt.prodMk (act_reg r h).continuousAt
  simpa [he] using ht.tendsto
theorem passage (hG:Guide (E:=E) a H b u) (hV:∀ᶠv in 𝓝 u,Isles a H v) (h:Bend (fit p u.2) m u.1)
    (hz:Right (fit p u.2) m u.1 (-1)) (hS:u∈coreS S) (hb:0<b) (hc:ContinuousAt (L p) u):
    ∃s:ℝ, s∈Icc (-b) 0∧∀ᶠz in 𝓝 (u.2,0),Ready r (-1) s z∧ advance r s z∈S∧
      (E≤label (fit p z.1)→E≤L p (advance r s z)):=by
  obtain ⟨s,hs,hq⟩:=gate r hG hV h
  have hi:(-1:ℝ)≠0:=by norm_num
  have hW:∀ᶠz in 𝓝 (u.2,0),E≤label (fit p z.1)→E≤L p (advance r s z):=by
    rcases hs with rfl|⟨_,hs⟩
    · exact Eventually.of_forall fun z hE=>by
        change E≤label (pointP r (-1) 0 z)
        rw [moved,zero_mul,add_zero];exact hE
    exact ((move r s h).eventually (hc.eventually_mem (Ioi_mem_nhds hs))).mono (fun _ h _=>h.le)
  have hd:s∈Icc (-b) 0:=by rcases hs with rfl|⟨rfl,_⟩ <;>simp [hb.le]
  refine ⟨s,hd,?_⟩
  filter_upwards [hq,course r h hi,bends r h,kind r h,hW,(move r s h).eventually (mem_interior_iff_mem_nhds.mp hS)]
    with z hk hG hB he hW hv
  have ht:0< iteratedDeriv 2 (Δ (fit p u.2) m) u.1:=by simpa [Right] using hz
  have he:=pos_of_mul_pos_left he ht.le
  exact ⟨⟨hG.1,⟨hB,hk,hG.2.1,hG.2.2.1,hG.2.2.2⟩,by simpa [Right]⟩,hv,hW⟩

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
