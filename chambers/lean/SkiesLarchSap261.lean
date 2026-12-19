import SkiesLarchExpel261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Trine Coast
open Dune.Arch (Falling)
variable {w:Data}
def Angle (p:Params):=p.θ<0∨(0<p.θ∧p.q<1/3)
structure Grove (v:Deck) (p:Params):Prop where
  tree:Bank p
  proper:Proper v p
  angle:Angle p
  rise:0<grade p
structure Sap (v:Deck) (p:Params):Prop extends Grove v p where
  falls:Falling p (vertex p)
  cross:∃x,Cross p (vertex p) x
  safe:¬circuit (v.rf p)
theorem Grove.minus (h:Grove v p) (hw:v.Placed p w):ell w<0:=by
  obtain ⟨s,hs,he⟩:=origin hw
  exact neg_of_mul_pos_right (he.symm.trans_gt h.rise) (neg_nonpos.mpr hs.le)
theorem Angle.shear (h:Angle p) (hw:v.Placed p w):w.m≠0:=by
  obtain ⟨u,hu,he⟩:=hw.coast.balance
  rw [hw.coincide] at he
  have hh:p.θ≠0:=h.elim (fun e=>e.ne) (fun e=>e.1.ne')
  exact right_ne_zero_of_mul (he.symm.trans_ne (mul_ne_zero hh hu.ne'))
theorem Sap.outer (h:Sap v p) (hw:v.Placed p w):Outer (-1) w:=by
  obtain ⟨x,hx⟩:=h.cross
  obtain ⟨G,hG⟩:=hw.Wake_iff.mpr ⟨_,hx.periodic⟩
  exact ⟨hw.h,hw.weak,hw.south,mul_pos_of_neg_of_neg neg_one_lt_zero (h.toGrove.minus hw),
    few hw.h hw.coast.ht (expel hw h.falls) ⟨G,hG.orbit⟩,hw.eq.symm ▸ h.safe,h.angle.shear hw⟩
theorem Sap.trunk (h:Sap v p):Descends p (vertex p):=by
  obtain ⟨x,hx⟩:=h.cross
  exact ⟨x,hx,fun y _ hy=>h.falls y hy⟩
theorem sap (h:Grove v p) (he:p.θ<0) (hz:∃x,Cross p (vertex p) x):Sap v p:=by
  have hv:=Dune.Arch.terminal_falls h.tree.toRest he (h.tree.grade ▸ h.rise.le)
  refine ⟨h,hv,hz,?_⟩
  obtain ⟨w,hw⟩:=h.proper.install
  obtain ⟨x,hx⟩:=hz
  obtain ⟨J,_,_,hj,_⟩:=Vale.first_range hx (hv _ hx) (lt_add_one x)
  rw [←hw.eq]
  exact clear hw he hj
theorem Grove.opens (h:Grove v p):side p false:=h.proper.2.1.opens
theorem Sap.surplus (h:Sap v p):p.θ<p.β:=by
  rcases h.angle with e|e
  · exact e.trans h.tree.away
  let b:=h.tree
  obtain ⟨x,u⟩:=h.cross
  obtain ⟨d⟩:=FourCycles.Saddle.upper_twoArcs u.L b.pos b.bank.ne'
    (fun t=>FourCycles.Confinement.upper_orbit u.periodic u.surrounds u.zero b.pos ⟨t,rfl⟩)
  exact Haven.surplus ⟨b.pos,b.left,b.k_pos,b.down,e.1⟩ b.pole b.away (d.paired b.range)
end Chambers.Skies.Median.Haven.Larch