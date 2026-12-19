import AscendDuneHome261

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

namespace Sail
open Equal (Level Sound)
open Shelf (room grade)
open Bautin.Sky.Press (V)
variable {a r s t:ℝ}
def β (c:Params) (a:ℝ) := (c.β/Shelf.scale c c.A)*Shelf.scale c a
def chart (c:Params) (a:ℝ) : Shelf.Site :=
  ((c.q,c.C),a,(c.C+(1+c.q)*c.t^2)*(1-a)-β c a,0)
def line (c:Params) (a:ℝ) := param (chart c a)
theorem sun (h:Sun c) (ha:0<a) : Sun (line c a) := ⟨ha,h.left,h.right,h.down,h.gap⟩
theorem zeros (h:Sun c) (ha:0<a) : (line c a).α=0 ∧ (line c a).β=β c a := by
  have hu:=sun h ha
  have hh:(line c a).α=0:=by
    unfold Params.α
    rw [height_eq hu.range,line,Shelf.height_form];simp [chart]
  refine ⟨hh,?_⟩
  have he:=(line c a).interpolate_e hu.pos hu.range.2.2.2
  rw [hh,sub_zero] at he
  exact sub_right_inj.mp he.symm
theorem level (h:Level c) (ha:0<a) : Level (line c a) :=
  ⟨sun h.toSun ha,(zeros h.toSun ha).1,h.tie,(zeros h.toSun ha).2.trans_gt
    (mul_pos (div_pos h.away (Shelf.scale_pos ..)) (Shelf.scale_pos ..))⟩
theorem start (h:Level c) : chart c c.A=codeP c := by
  have hu:=c.interpolate_e h.pos h.toSun.range.2.2.2
  rw [h.weak,sub_zero] at hu
  have hz:Ascend.height c (Ascend.base c)=0:=by
    rw [←height_eq h.toSun.range]
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp h.weak).resolve_right (add_pos zero_lt_one h.pos).ne')
  rw [chart,β,div_mul_cancel₀ _ (Shelf.scale_pos ..).ne',←hu,Shelf.code,hz]
theorem identity (h:Level c) : line c c.A=c := by rw [line,start h,Shelf.recover]
theorem again (h:Level c) (ha:0<a) : chart (line c a) t=chart c t := by
  have hu:β (line c a) t=β c t := by
    unfold β
    rw [(zeros h.toSun ha).2]
    change ((c.β/Shelf.scale c c.A)*Shelf.scale c a)/Shelf.scale c a*Shelf.scale c t=_
    rw [mul_div_cancel_right₀ _ (Shelf.scale_pos ..).ne']
  rw [chart,hu];rfl
theorem speed (h:Sun c) (ha:room c a≠0) : HasDerivAt (β c) (-β c a/room c a) a := by
  have hk:=h.k_pos
  have hh:=(((hasDerivAt_id' a).const_mul c.k).const_sub (1+c.q)).log ha
  apply ((hh.div_const c.k).exp.const_mul (c.β/Shelf.scale c c.A)).congr_deriv
  unfold β Shelf.scale room
  field_simp
theorem reg (h:Sun c) (ha:room c a≠0) : ContinuousAt (chart c) a := by
  have hh:ContinuousAt (β c) a:=(speed h ha).continuousAt
  unfold chart;fun_prop
end Sail
end Chambers.Ascend.Dune
