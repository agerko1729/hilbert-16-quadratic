import AscendDuneLoomCourse261
import AscendDuneLoomOpens261
import AscendDuneLoomFalls261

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

open scoped ContDiff
variable {a:Scene p m} {k:Fold a x} (r:Road k.value (codeP p))
variable {i b:ℝ} {z:Base×ℝ}
local notation "bp"=>Ascend.base
open Shelf (forcing label scale offset)

def permit (p:Params) (d:Base) (b:ℝ):Prop:=
  ¬circuit (model p) ∨ (¬Nonempty (Flight p) ∧ Wall.Opens p d) ∨
    (¬Nonempty (Flight p.flipped) ∧ b=0)

theorem select (h:Bend p m x) (hi:i≠0):∃b:ℝ,(b=0∨sunken p≤p.e) ∧
    ∀ᶠz in 𝓝 (bp p,0),permit (pointP r i b z) (velocity r i b z) b:=by
  by_cases he:circuit (model p)
  swap
  · have hc:=Limit.simple_no_circuit (fun _ hh=>(h.good.pure _ hh).ne') h.side.infinity he
    have hg:∀ᶠv in 𝓝 (bp p),¬circuit (model (fit p v)):= ((fit_cont p).continuousAt (x:=bp p)).eventually (p:=fun f=>¬circuit f) hc
    refine ⟨0,.inl rfl,?_⟩
    exact ((movement r h).eventually hg).mono (fun _ h=>.inl h)
  rcases h.side.circuit_emits h.good.pure he with ⟨⟨u⟩⟩|⟨⟨u⟩⟩
  · refine ⟨0,.inl rfl,?_⟩
    exact ((movement r h).eventually (Wall.no_back u h.side h.toRed h.flat)).mono (fun _ h=>.inr (.inr ⟨h,rfl⟩))
  obtain ⟨_,hB⟩:=h.toRed.box h.side h.beta.le
  obtain ⟨t,ht⟩:=Wall.choose (i/p.direction.A) h.side u h.toRed hB h.flat a.thread
  let b:=t/Shelf.scale p p.A
  have hb:Wall.Opens p (velocity r i b (bp p,0)):=by
    rw [course_seed r h hi,show b*Shelf.scale p p.A=t from div_mul_cancel₀ _ (Shelf.scale_pos _ _).ne']
    exact ht
  have hf:=movement r (i:=i) (b:=b) h
  refine ⟨b,.inr (Wall.force h.side hB u h.toRed).2,?_⟩
  filter_upwards [hf.eventually (Wall.no_front u h.side h.toRed h.flat),
    (hf.prodMk_nhds (vel_reg r h).tendsto).eventually (Wall.Opens.near h.side hb)] with z hz hU
  exact .inr (.inl ⟨hz,hU⟩)

structure Step (p:Params) (m:Plane) (x:ℝ) (i b:ℝ) (d:Base):Prop extends Bend p m x where
  permit:permit p d b
  rate:d.1=i
  changeE:d.2.1=i/p.direction.A*p.direction.e+b*Shelf.scale p p.A
  tangent:∀a:Scene p m,col a.thread.val (0,d) (loc p x)=0

def Right (p:Params) (m:Plane) (x i:ℝ):=i*iteratedDeriv 2 (Δ p m) x<0
variable {d:Base}

theorem clears (h:Step (g t) m x i b d) (hr:Right (g t) m x i) (ht:Track g d 1 t)
    (hf:Touch 1 false f (codeP (g t)))
    (he:∃ᶠz in 𝓝[<] t,∃m x,Jointly 1 f (g z) m x ∧ Right (g z) m x i):¬circuit (model (g t)):=by
  intro hn
  have hg:=h.toBend.good
  have hh:=h.side.circuit_emits hg.pure hn
  rcases h.permit with hu|⟨hu,hw⟩|⟨hu,hb⟩
  · exact hu hn
  · obtain ⟨u⟩:=hh.resolve_left hu
    apply Wall.passive ht u h.side hw
    refine he.mono ?_
    rintro _ ⟨m,x,hW,_⟩
    exact ⟨hW.toBend.good,hW.top⟩
  obtain ⟨u⟩:=hh.resolve_right hu
  rcases le_or_gt (iteratedDeriv 2 (Δ (g t) m) x) 0 with hw|hw
  · exact inactive h.toRed h.side hg h.flat hf hw ⟨u⟩
  have hi:i<0:=neg_of_mul_neg_left hr hw.le
  obtain ⟨a⟩:=bend_scene h.toBend
  have hA:=source h.toBend
  have heq:d.2.1=i/(g t).direction.A*(g t).direction.e:=by simpa [hb] using h.changeE
  obtain ⟨l,r,hR,hU⟩:=active_push h.toBend u a.thread (h.tangent a)
    (h.rate.trans (div_mul_cancel₀ i hA.ne').symm) heq (div_neg_of_neg_of_pos hi hA)
  apply Wall.active ht l hg h.side.theta hR hU
  refine he.mono ?_
  rintro _ ⟨m,x,hW,hK⟩
  exact ⟨_,hW.still,exterior hW (pos_of_mul_neg_right hK hi.le)⟩
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
