import AscendDuneBoomSlide261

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

open FourCycles.Focus.General in
theorem Floor.third (h:Floor p (vertex p)) (w:Focused p) (hz:Hopf.first (model p) (vertex p)=0)
    (hs:Focused.strength p=5):False:=by
  have ht:=FlatSheet.focus_trace w
  have hd:D4 (mode (field (model p)) (vertex p))=0:=by simpa [Hopf.first] using hz
  obtain ⟨ha,hs⟩:=w.third hz hs
  have:=ht.wpos
  let P:=order ht (F8 _ hd ha) hs.ne
  have hP:P.c<0:=mul_neg_of_pos_of_neg (by positivity) hs
  obtain ⟨H⟩:=ht.sectionFlow
  obtain ⟨R,hR,hg⟩:=prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  obtain ⟨r,hr,h₁⟩:=Chambers.Hopf.stable_test P ht (mul_pos_of_neg_of_neg hP (show (-1:ℝ)<0 by norm_num)) hR
  have hu:=hg.self_of_nhds
  have hs:Duets.Stem p (vertex p) r:=by
    simp only [FourCycles.Flow.field_coefficients,model_field] at hu
    exact fun y hy=>hu y (by rw [abs_of_pos hy.1];exact hy.2.trans_lt hr.2) w.zero hy.1
  have hv:=h₁.self_of_nhds ((evalu ..).symm.trans w.zero)
  have hv:Δ p (vertex p) r<0:=by simpa [Chambers.Hopf.displacement,model_field] using hv
  exact hv.not_ge (h r hr.1 hs)

structure Destination (f:Coeff) (p:Params) extends Border 2 f p (vertex p) 0 (-1) 1 where
  rest:Rest p
  flat:Hopf.first (model p) (vertex p)=0
  short₅:Focused.strength p<5
theorem Destination.focus (h:Destination f p):Focused p:=⟨Arch.rest h.rest h.side.theta,h.rest.positive⟩
theorem Destination.empty (h:Destination f p):∀x,¬Cross p (vertex p) x:=
  (limit_floor h.toBorder).empty h.rest h.good h.side.theta
theorem reached (h:Rig 2 false p) (ht:p.θ<0):∃q,Nonempty (Destination (model p) q):=by
  obtain ⟨q,m,x,h⟩:=lifts h ht
  obtain ⟨q,m,x,⟨v⟩⟩:=Ends.maximum h.contact h.right 1
  have hh:=weak_limit v
  obtain ⟨hm,ha⟩:=wide_vertex v.side v.zero v.hy hh
  subst m
  have a:=v.good.rest ha
  have hF:=limit_floor v
  have hz:=Stitch.retract v (hF.score a v.good v.side.theta) a
  subst x
  have hs:=Stitch.seed v a
  rcases (v.box.ceiling_strength v.side).lt_or_eq with hv|hv
  · exact ⟨q,⟨v,a,hs,hv⟩⟩
  exact (hF.third ⟨Arch.rest a v.side.theta,a.positive⟩ hs hv).elim
theorem ordered_of_weak
    (h:∀f g p q,Destination f p→Destination g q→Skies.Median.Access f g):Ordered 2 false true:=by
  intro p q hp hq ht hu
  obtain ⟨x,⟨hx⟩⟩:=reached hp ht
  obtain ⟨y,⟨hy⟩⟩:=reached hq hu
  exact h _ _ x y hx hy

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
