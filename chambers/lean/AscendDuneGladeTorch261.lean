import AscendDuneGladeBlaze261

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

theorem BasePoint.dim (w:BasePoint p m) (hg:Good p) (hv:p.α=0) (hx:Cross p m x) (hd:deriv (Δ p m) x=0):
    ¬Nonempty (Bautin.Sky.Flight p):=by
  obtain ⟨rfl,k⟩:=w.joined hv
  have hdet:0<(drive.shift p 0).field.det (vertex p):=by simpa using k.positive
  have he:(drive.shift p 0).field.eval (vertex p)=0:=by simpa using k.zero
  obtain ⟨u,hu,ha,he⟩:=drive.analytic_mark p w.range (b:=vertex p) w.pos he hdet
  obtain ⟨i,hi,hj⟩:=exists_between hx.ray.pos
  have hb:=(w.burn hv hx hd.ge).shifts hg w.angle hv hi hu ha he
  have hh:Cross (drive.shift p 0) (u 0) x:=by simpa only [Drive.zero,hu] using hx
  have hn:One.Stable.Neutral (drive.shift p 0):=by simpa using w.stable hv
  have hV:=ChamberInputs.DriveTest.split_returns w.range w.left (g:=drive) (by simp [drive,Drive.eval])
    ha he hh (hn _ _ hh) (show x∈Ioo i (x+1) from ⟨hj,lt_add_one _⟩)
  rw [Duets.D,delta_eq hx.ray hx.zero] at hd
  have h₀:deriv (rayReturn (drive.shift p 0).field (u 0)) x=1:=by
    simpa only [Drive.zero,hu] using sub_eq_zero.mp hd
  obtain ⟨t,ht,⟨l,v,hl,_,h₁,h₂,_,_,he⟩,hg,hT,hm,s,hs,hx⟩:=(eventually_mem_nhdsWithin.and (hV.and hb)).exists
  let a:Stack (drive.shift p t) (u t):=⟨s,l,v,hs.trans hl.1,he h₀,hx,h₁,h₂,hm.ne'⟩
  exact fired_no_front ht hg (a.descends (hg.toSun.large hT) hg.away.le)
theorem BasePoint.facet (w:BasePoint p m) (hb:Fence.Two.Below p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0):
    Facet p m x∧¬Nonempty (Bautin.Sky.Flight p):=by
  rcases w.box.1.eq_or_lt with hv|hv
  · have hh:=w.enclosed hv.symm hb hx hd.ge
    exact ⟨⟨hh,w.angle,hx,hd,bent (w.stable hv.symm) hx hd⟩,w.dim hh hv.symm hx hd⟩
  have hh:=(w.desk hv hb hx).toGood
  obtain ⟨P,hP⟩:=rail hh w.angle (w.cold hv) hx
  exact ⟨⟨hh,w.angle,hx,hd,bent (opposite_neutral hP.repr hP.sink) hx hd⟩,inactive hh w.angle (w.cold hv) hx hd⟩

end Glade

end Chambers.Ascend.Dune
