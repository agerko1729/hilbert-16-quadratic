import AscendDuneTwigLink261
import AscendDuneTwigYard261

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

namespace Twig
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth)
open Knit (frame origin stem key put frame_origin frame_reg put_stem Vars M W D Row Key W_coeff W_smooth M_smooth yard)
local notation "DN" => Knit.D
local notation "origin" => Knit.origin
variable {L R:ℝ}

open FourCycles.Confinement.Hopf (Bands band_birth inner_sign near_good)
open FourCycles.Confinement (LyapOrder)
variable {b:Bool}

namespace Tie
open Balance (unit C A atP tent cap)
variable {t:Plane} {β:ℝ}

structure Eligible (b:Bool) (p:Params):Prop extends Good p where
  pole:p.α=0
  tie:p.θ=0
  slope:p.A=idx p
  classQ:side b (3*p.q-1)
namespace Eligible
variable (h:Eligible b p)
include h
theorem level:Equal.Level p:=⟨h.toSun,h.pole,h.tie,h.away⟩
theorem stable:Balance.Stable p (!b):=by
  have hs:=h.classQ
  constructor
  · unfold Balance.u Params.k
    cases b <;> simp [side] at hs ⊢ <;> linarith only [hs]
  change (p.A-idx p)*_≤0
  rw [h.slope,sub_self,zero_mul]
theorem strength:0<(5-Focused.strength p)*sign b:=by
  have hq:=h.left
  have he:5-Focused.strength p=(3*p.q-1)/p.q:=by
    unfold Focused.strength;rw [h.slope];unfold FourCycles.One.index Params.k
    field_simp;ring
  rw [he,div_mul_eq_mul_div]
  exact div_pos ((side_mul _).mp h.classQ) hq
theorem score:Ascend.score p=0:=by
  rw [Ascend.score,h.tie,h.slope]
  unfold FourCycles.One.index;rw [mul_div_cancel₀ _ h.left.ne'];ring
theorem valid:Field p b:=by
  let w:=h.toGood.rest h.pole
  have he:Focused.strength p≠5:=Ne.symm (sub_ne_zero.mp (left_ne_zero_of_mul h.strength.ne'))
  exact ⟨⟨h.toGood,h.pole,he⟩,h.score,h.strength,
    Equal.clear h.toSun h.away h.pure (Balance.miss h.level h.stable) h.level.down_miss w.zero w.pos w.weak⟩
theorem inside:codeP p∈yard b:=by
  let u:Plane:=(p.q,1)
  have he:u∈base b:=⟨h.left,h.right,zero_lt_one,h.classQ,rfl⟩
  have hp:A u=p.A:=by unfold A u;rw [h.slope];exact one_mul _
  have hc:C u=p.C:=by
    have ht:=h.tie
    unfold Params.θ Params.k at ht
    change -(p.q*(1+p.q)/((1-p.q)*(1+2*p.q)^2))=p.C
    linarith only [ht]
  have hh:Balance.unit u p.β=codeP p:=by
    rw [←Knit.put_stem (h.toGood.rest h.pole)]
    unfold Balance.unit;rw [hc,hp]
    have hg:=p.interpolate_e h.pos h.toSun.bank.ne'
    rw [h.pole,sub_zero] at hg
    change ((p.q,p.C),p.A,(p.C+(1+p.q)*p.t^2)*(1-p.A)-p.β,0)=_
    rw [←hg];rfl
  exact ⟨u,he,p.β,by simpa [atP,hh] using h.toGood,hh⟩
end Eligible
theorem eligible (hv:v∈yard b):Eligible b (param v):=by
  obtain ⟨t,h,β,hp,rfl⟩:=hv
  refine ⟨hp,pole h,angle h,?_,h.2.2.2.1⟩
  change t.2*((1-t.1)/t.1)=_
  rw [h.2.2.2.2,one_mul];rfl
def Home (b:Bool) (f:Coeff):=∃p,Eligible b p ∧ Touch 2 b f (codeP p)
theorem Home.same {g:Coeff} (h:Home b f) (k:Home b g):Visit f g:=by
  obtain ⟨p,hp,ht⟩:=h
  obtain ⟨q,hq,hu⟩:=k
  exact hq.valid.same (Field.path connected (fun _ hv=>(eligible hv).valid) hp.inside hq.inside ht) hu
end Tie
end Twig
end Arch
end Chambers.Ascend.Dune
