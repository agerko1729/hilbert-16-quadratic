import AscendDunePivot261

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
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

namespace Equal
def ceiling (c:Params) := (1+c.A)*c.t^2*((1+c.q)*(1-c.A))^2/(4*c.q*c.A)
def Sound (c:Params) := ∀y∈Icc (-1) c.A,y≠0→Rock.B c y<0
theorem Level.value (h:Level c) : c.field.det (vertex c)= -c.A*Rock.B c c.A := by
  have ha:=h.pos
  have hq:=h.left
  simp [vertex,Field.det,Params.field,Poly.dx,Poly.dy,Rock.B,Rock.L]
  rw [c.interpolate_e ha h.toSun.range.2.2.2,h.weak]
  dsimp [Params.t];field_simp;ring

theorem Level.sound (h:Level c) (hh:Good c) : Sound c := by
  intro y hy he
  have hv:=hh.rest h.weak
  rcases hy.2.eq_or_lt with rfl|hr
  · exact neg_of_mul_pos_right (h.value ▸ hv.positive) (neg_nonpos.mpr h.pos.le)
  have hu:0<c.R y := by
    rcases he.lt_or_gt with hu|hu
    · have hd:0<c.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.away
      rcases hy.1.eq_or_lt with rfl|ho
      · exact hd
      exact rise hh.pure hu ho hd.le
    exact lt_of_not_ge fun hn=>hv.flat.ge.not_gt (fall hh.pure hu hr hn)
  rw [Rock.force hv he] at hu
  exact neg_of_mul_pos_right hu (sub_nonpos.mpr hr.le)
theorem Level.good (h:Level c) (hh:Sound c) : Good c := by
  have hd:0<c.field.det (vertex c) := by
    rw [h.value]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.pos) (hh _ ⟨by linarith only [h.pos],le_rfl⟩ h.pos.ne')
  have hv:Rest c:=⟨h.toSun,h.weak,h.away,hd⟩
  have hu {y} (ht:-1≤y) (hy:y<c.A) (he:y≠0) : 0<c.R y := by
    rw [Rock.force hv he]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hy) (hh _ ⟨ht,hy.le⟩ he)
  exact hv.unbroken h.tie.le (fun _ hy ht=>hu (by linarith only [hy]) ht hy.ne')
    (fun _ ht hy=>hu ht (hy.trans h.pos) hy.ne)
theorem high (h:Sun c) (hh:ceiling c<c.β) : Sound c := by
  intro y hy he
  let a:=c.q*c.A
  let d:=(1+c.q)*(1-c.A)
  have hp:0<a:=mul_pos h.left h.pos
  have ha:0<4*a:=by positivity
  have hx:0≤1+y:=by linarith only [hy.1]
  have hs:(d*y-a)/y^2≤d^2/(4*a) := by
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero he) ha).mpr
    nlinarith only [sq_nonneg (d*y-2*a)]
  have hl:Rock.L c y≤c.t^2*(d^2/(4*a)) := by
    rw [Rock.L,mul_div_assoc]
    exact (add_le_of_nonpos_left h.down.le).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  apply sub_neg.mpr
  apply lt_of_le_of_lt _ hh
  calc
    (1+y)*Rock.L c y ≤(1+y)*(c.t^2*(d^2/(4*a))) := mul_le_mul_of_nonneg_left hl hx
    _ ≤ (1+c.A)*(c.t^2*(d^2/(4*a))) := mul_le_mul_of_nonneg_right (by linarith only [hy.2]) (by positivity)
    _ = ceiling c := by unfold ceiling d a;ring
end Equal
end Chambers.Ascend.Dune
