import AscendDuneDockOne261
import AscendDuneDrySink261
import AscendDuneRails261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Fence.Port (Pair)
def Gap (p:Params):=p.β-p.α/p.A
theorem rail (w:Good p) (ht:p.θ<0) (hs:p.field.trace m<0) (hx:Cross p m x):
    ∃b,Rail p b:=by
  have hm:m∈p.field.marks:=⟨_,strong_orbit hx.periodic hx.zero (horiz p) hs.ne hx.surrounds⟩
  obtain ⟨⟨a,ha,hd⟩,_⟩:=ChamberInputs.larger_sink_curvature w.pos w.left w.toSun.k_pos ht w.away.le hx.pos hs hm
  let c:=w.toSun.large ht
  have h:0<p.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one w.pos)).mp w.away
  have hh:1<a.S:=by
    rw [(Fence.Two.levels ha).2] at h
    exact sub_pos.mp (pos_of_mul_pos_right h (mul_pos a.u_pos (add_pos a.ρ_pos zero_lt_one)).le)
  obtain ⟨G,hG⟩:=hm
  exact ⟨a,⟨c,ha,hd.le,hh⟩,Duets.pure_below c w.pure h,hd,(Saddle.regular_nest c.hp hx.pos).flight G hG⟩
variable {P:Positive.Profile}
theorem reaches (h:Rail p P) (hq:p.q≤1/3):idx p<p.A:=by
  obtain ⟨v⟩:=h.flight
  exact ((One.sink_occupation h.repr h.sink v).2.2.2 (.inl hq)).1
theorem rigid (h:Rail p P) (hs:p.field.trace m<0) (a:Pair p m):
    0<deriv (Δ p m) a.lo ∧ deriv (Δ p m) a.hi<0 ∧ ∀x,Cross p m x→x=a.lo ∨ x=a.hi:=by
  have hl:=ChamberInputs.DriveTest.simple_pair h.repr h.sink a.left a.right a.lt
  have hg:=enclosed_good a.left.surrounds a.left.zero
  have hm (x) (hx:Cross p m x):x=a.lo ∨ x=a.hi:=by
    rcases lt_trichotomy x a.lo with ht|ht|ht
    · exact (ChamberInputs.DriveTest.no_three h.repr h.sink ⟨hg,hs⟩ hx a.left a.right ht a.lt).elim
    · exact .inl ht
    rcases lt_trichotomy x a.hi with hh|hh|hh
    · exact (ChamberInputs.DriveTest.no_three h.repr h.sink ⟨hg,hs⟩ a.left hx a.right ht hh).elim
    · exact .inr hh
    exact (ChamberInputs.DriveTest.no_three h.repr h.sink ⟨hg,hs⟩ a.left a.right hx a.lt hh).elim
  have he:deriv (Δ p m) a.lo≠0:=by rw [Duets.D,delta_eq a.left.ray a.left.zero,sub_ne_zero];exact hl.1
  have hf:deriv (Δ p m) a.hi≠0:=by rw [Duets.D,delta_eq a.right.ray a.right.zero,sub_ne_zero];exact hl.2
  obtain ⟨x,hx,hc,hd⟩:=sink_up a.left hs
  rw [(hm x hc).resolve_right (hx.trans_lt a.lt).ne] at hd
  have hu:=hd.lt_of_ne he.symm
  obtain ⟨y,hy,hg⟩:=Duets.downward a
  have hv:=(hm y hy).resolve_left fun e=>hu.not_ge (e ▸ hg)
  rw [hv] at hg
  exact ⟨hu,hg.lt_of_ne hf,hm⟩
theorem falls (w:Good p) (ht:p.θ<0) (hs:p.field.trace m<0) (a:Pair p m):Descends p m:=by
  obtain ⟨_,h⟩:=rail w ht hs a.left
  obtain ⟨_,hh,hv⟩:=rigid h hs a
  exact ⟨_,a.right,fun _ hu hx=>((hv _ hx).resolve_left (a.lt.trans_le hu).ne').symm ▸ hh⟩

end Glade

end Chambers.Ascend.Dune
