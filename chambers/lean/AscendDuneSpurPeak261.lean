import AscendDuneSpurInput261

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

open Ends (Border)
variable {s : ℝ} (h:Border n f p m x i s)

theorem no_tip (h:Border 1 f p m x 1 1) (j:Tip p m x):False:=by
  obtain ⟨a⟩:=j.spot
  obtain ⟨l,k,hl,hh⟩:=choose j a h.good h.touch (.inl rfl)
  obtain ⟨T,hT,v,hK,hd,hr,hJ,hA,hE⟩:=reach k h j hl hh
  have hW:∀t∈Icc 0 T,1*k.turn (go v t)<0:=by
    intro t ht
    rw [one_mul] at hd ⊢
    have hu:AntitoneOn (k.turn ∘ go v) (Icc 0 T):=(k.down (fun _ ht=>(hr _ ht).1.step)).antitoneOn
    have hv:=hu ⟨le_rfl,hT.le⟩ ht ht.1
    simp only [Function.comp_apply,ray₀] at hv
    exact hv.trans_lt hd
  have hu:=along k (.inl rfl) j.grow hK hr hW T ⟨hT.le,le_rfl⟩
  let w:=go v T
  have he:Right (paramP k w) (center k w) w.1 1:=by
    rw [Right,(hr _ ⟨hT.le,le_rfl⟩).1.second,one_mul];exact hJ
  have hx:=h.max (k.pass w).2 ⟨hE.le,_,_,hu,he⟩
  rw [one_mul,one_mul] at hx
  exact hA.not_ge hx

def Prong (f:Coeff):Prop:=∃p m x,Tip p m x ∧ ¬circuit (model p) ∧ Touch 1 false f (codeP p)
theorem touch_tip (h:Border 1 f p m x (-1) (-1)) (j:Tip p m x):Prong f:=by
  obtain ⟨a⟩:=j.spot
  obtain ⟨l,k,hl,hh⟩:=choose j a h.good h.touch (.inr rfl)
  obtain ⟨T,hT,v,hK,hd,hr,hJ,hA,hE⟩:=reach k h j hl hh
  let J:=k.turn ∘ go v
  have hW:ContinuousOn J (Icc 0 T):=fun _ ht=>(k.flow (hr _ ht).1.step).continuousAt.continuousWithinAt
  have hD:0<J 0:=by simpa [J] using hd
  obtain ⟨s,hs,he⟩:=intermediate_value_Icc' hT.le hW ⟨hJ.le,hD.le⟩
  have hp:0<s:=hs.1.lt_of_ne (by rintro rfl;exact hD.ne' he)
  have hz:StrictAntiOn J (Icc 0 T):=k.down (fun _ ht=>(hr _ ht).1.step)
  have hh:∀t∈Ico 0 s,(-1)*k.turn (go v t)<0:=by
    intro t ht
    have ha:=hz ⟨ht.1,ht.2.le.trans hs.2⟩ hs ht.2
    rw [he] at ha
    rw [neg_one_mul];exact neg_neg_of_pos ha
  exact ⟨_,_,_,tip k (hr s hs).1 he,summit k (.inr rfl) j.grow hp hK (fun t ht=>hr _ ⟨ht.1,ht.2.trans hs.2⟩) hh⟩

theorem weak_max (h:Border 1 f p m x 1 1):p.field.trace m=0:=by
  rcases h.limit with ⟨_,hz⟩|hv
  · exact hz
  rcases h.heat.eq_or_lt with ht|ht
  · exact ht.symm
  have hd:=(h.curvature hv).1
  exact (no_tip h ⟨⟨hv,hd.ge,ht⟩,h.side,h.good.away,hd,h.no_bend one_ne_zero ht hv⟩).elim
theorem weak_min (h:Border 1 f p m x (-1) (-1)):p.field.trace m=0 ∨ Prong f:=by
  rcases h.limit with ⟨_,hz⟩|hv
  · exact .inl hz
  rcases h.heat.eq_or_lt with ht|ht
  · exact .inl ht.symm
  have hd:=(h.curvature hv).1
  exact .inr (touch_tip h ⟨⟨hv,hd.ge,ht⟩,h.side,h.good.away,hd,h.no_bend (by norm_num) ht hv⟩)
end Wheel

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
