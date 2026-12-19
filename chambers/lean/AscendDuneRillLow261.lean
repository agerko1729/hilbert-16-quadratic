import AscendDuneRillReed261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

theorem pole_P (h:Good p) (he:p.α=0) (hy:0<y):P p y<p.β:=by
  have w:=h.rest he
  have hs:=force h.toSun hy.ne'
  rw [he,zero_mul,sub_zero] at hs
  rcases lt_trichotomy y p.A with hh|rfl|hh
  · have ht:0<p.R y:=lt_of_not_ge fun hn=>(fall h.pure hy hh hn).ne w.flat
    exact sub_neg.mp (neg_of_mul_pos_right (hs.symm.trans_gt ht) (sub_nonpos.mpr hh.le))
  · have hn:=w.positive
    rw [(station h.toSun w.zero).2.2.2.1] at hn
    have hu:slope p p.A<0:=neg_of_mul_pos_right hn (neg_nonpos.mpr hy.le)
    rw [Stream.rise h.toSun hy.ne',he] at hu
    linarith only [hu]
  exact sub_neg.mp (neg_of_mul_neg_right (hs.symm.trans_lt (fall h.pure h.pos hh w.flat.le)) (sub_nonneg.mpr hh.le))
theorem Seed.ascending (h:Seed p) (hg:Good p) (u:Reed p s)
    (ha:p.A≤s) (hu:s≤center p):Good (point p s):=by
  let k:=seed h.toSun h.angle u
  have hk:=h.toSun.k_pos
  have hq:=h.left
  have hp:=h.pos
  have hθ:=h.angle
  have hd:p.β≤(point p s).β:=by
    rw [←h.depth_eq,show (point p s).β=depth p s from (Arch.zeros h.toSun u.pos).2]
    unfold depth
    have hr:=u.front
    gcongr
  have hb (y:ℝ) (hy:0<y):P (point p s) y<(point p s).β:=by
    have hl:Rock.L (point p s) y≤Rock.L p y:=by
      change p.C+p.t^2*((1+p.q)*(1-s)*y-p.q*s)/y^2≤p.C+p.t^2*((1+p.q)*(1-p.A)*y-p.q*p.A)/y^2
      gcongr
    exact ((mul_le_mul_of_nonneg_left hl (add_pos zero_lt_one hy).le).trans_lt (pole_P hg h.pole hy)).trans_le hd
  refine k.slim.bay ⟨fun y hy hr=>k.course.inside (by linarith only [hy]) hr hy.ne' (hb y hy),
    k.course.arrive (hb _ k.pos)⟩ (k.course.exit (Stream.tight k.toSun ?_))
  change s≤1
  exact hu.trans ((div_le_one (add_pos zero_lt_one hq)).mpr (by unfold Params.k;linarith))

end Stream.Rill
end Chambers.Ascend.Dune
