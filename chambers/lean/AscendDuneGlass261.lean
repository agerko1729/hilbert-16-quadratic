import AscendDunePair261
import SkiesLandings261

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
open Skies.Median (Access)
abbrev Visit := Skies.Median.Access
open Bautin (model)
variable {u : Site} {z : Plane} {c : Params}
structure Sun (c : Params) : Prop where
  pos : 0<c.A
  left : 0<c.q
  right : c.q<1
  down : c.C<0
  gap : 0<1+4*c.k*c.C
structure Glass (n : ℕ) (c : Params) (m z : Plane) : Prop extends Sun c where
  live : model c∈U
  pure : Pure (model c)
  up : 0<m.2
  zero : c.field.eval m=0
  low : z.2<0
  other : c.field.eval z=0
  count : sizes (model c) m=twins n

theorem Sun.range (h : Sun c) : c.saddleRange := c.saddleRange_of_positive h.pos h.left h.right
theorem Sun.large (h : Sun c) (ht : c.θ<0) : LargerSide c := ⟨h.pos,h.left,h.right,h.gap,ht⟩
theorem Span.glass (h : Span u m z) (ha : 0<u.a) (hr : u.emit∈U)
    (hs : sizes u.emit m=twins n) :
    ∃ c r t, Glass n c r t ∧ Visit u.emit (model c) ∧ ∃ s:ℝ,0<s ∧
      c.field.trace r=s*tr u.emit m ∧ c.field.trace t=s*tr u.emit z := by
  have hu := h.toCanvas
  have hq := hu.left
  have hN : 0<u.raw.N := mul_pos (mul_pos hu.tilt (by positivity)) ha
  obtain ⟨w⟩ := Tests.roots hN
  have hc : Sun w.params := by
    refine ⟨div_pos w.hr w.hs,hu.left,hu.right,div_neg_of_neg_of_pos hu.small (sq_pos_of_pos hu.tilt),?_⟩
    change 0<1+4*(1-u.raw.q)*(u.raw.C/u.raw.B^2)
    have hB := hu.tilt.ne'
    rw [show 1+4*(1-u.raw.q)*(u.raw.C/u.raw.B^2)=(u.raw.B^2+4*(1-u.raw.q)*u.raw.C)/u.raw.B^2 by field_simp]
    exact div_pos hu.gap (sq_pos_of_ne_zero hB)
  have ht : 0<w.change.scale := inv_pos.mpr (mul_pos hu.tilt w.hs)
  have hp := hu.push
  have hg : u.raw.make∈U := hp.regular.mpr hr
  have hj := directed_model w ht hg
  have hA := (Access.frame hp hg).symm.trans (Access.from_join hj)
  let a := fun x=>w.change.map (u.point x)
  have he (x) (hx : vel u.emit x=0) : w.params.field.eval (a x)=0 := by
    apply w.change.equilibrium
    rw [←Tests.spec,field_eval,hu.mark hx]
  have hb (x) : w.params.field.trace (a x)=w.change.scale*tr u.emit x := by
    rw [show a x=w.change.map (u.point x) from rfl,Tests.Roots.scalar]
    apply congrArg (w.change.scale* ·)
    rw [←Tests.spec,field_trace,Site.point,(hp.eigenvalues x).1]
  refine ⟨_,a m,a z,⟨hc,hj.target_mem,Duets.OneEach.same_pure (hu.pure h.pure) hj,
    Tests.Roots.mot w (by rw [Site.image];exact h.first),he m h.zero,
    Tests.Roots.neg w (by rw [Site.image];exact h.west),he z h.other,?_⟩,hA,_,ht,hb m,hb z⟩
  have hv := (sizes_scale w.change.nz u.raw.make (u.point m)).trans ((push_model w).sizes_eq (u.point m))
  rw [mat] at hv
  exact hv.symm.trans ((hp.sizes_eq _).symm.trans hs)

theorem dual_trace (u : Site) (m : Plane) : tr u.dual.emit (Site.turn m)= -tr u.emit m := by
  rw [←Site.turn_eq,(u.dualize.eigenvalues m).1,Node.neg_tr]
theorem dual_sizes (u : Site) (m : Plane) : sizes u.dual.emit (Site.turn m)=sizes u.emit m := by
  rw [←Site.turn_eq,←u.dualize.sizes_eq,←sizes_neg]
theorem dual_live (hr : u.emit∈U) : u.dual.emit∈U := u.dualize.regular.mpr ((neg_U _).mpr hr)
theorem dual_access (hr : u.emit∈U) : Visit u.emit u.dual.emit :=
  (show Visit u.emit (-u.emit) from ⟨(true,false),.refl ((neg_U _).mpr hr)⟩).trans
    (Access.frame u.dualize (dual_live hr)).symm

end Chambers.Ascend.Dune
