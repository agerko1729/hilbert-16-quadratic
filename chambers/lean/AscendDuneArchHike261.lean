import AscendDuneArchFlight261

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

theorem all_ramp (h:Good p) (hp:p.α=0) (hy:0<y):Stream.P p y<p.β:=by
  rcases le_or_gt y p.A with he|he
  · exact ramp h hp ⟨by linarith,he⟩ hy.ne'
  have hv:=Dune.fall h.pure h.pos he (h.rest hp).flat.le
  rw [Stream.force h.toSun hy.ne',hp,zero_mul,sub_zero] at hv
  exact sub_neg.mp (neg_of_mul_neg_right hv (sub_pos.mpr he).le)
theorem grow_ramp (h:Sun p) (ha:p.A≤a) (hy:0<y):Stream.P (point p a b) y≤Stream.P p y:=by
  change (1+y)*(p.C+p.t^2*((1+p.q)*(1-a)*y-p.q*a)/y^2)≤
    (1+y)*(p.C+p.t^2*((1+p.q)*(1-p.A)*y-p.q*p.A)/y^2)
  have hh:=h.left
  gcongr
theorem uphill (h:Good p) (hp:p.α=0) (ht:p.θ<0) (ha:p.A≤a) (hv:a≤port p)
    (hb:p.β≤b):Good (point p a b):=by
  have hy:=h.pos.trans_le ha
  have hs:=lane h.toSun hy (h.away.trans_le hb) ht
  have he:=zeros (b:=b) h.toSun hy
  apply bank hs he.1
  intro y hY hn
  rcases hn.lt_or_gt with hu|hu
  swap
  · rw [he.2]
    exact ((grow_ramp h.toSun ha hu).trans_lt (all_ramp h hp hu)).trans_le hb
  have hw:0≤Dune.Stream.hi (point p a b):=by
    change 0≤room p a
    rw [room_id h.toSun]
    exact mul_nonneg h.k_pos.le (sub_nonneg.mpr hv)
  have hh:=Dune.Stream.rear hs.toSun hw hu
  exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hY.1]) (hh.trans ht.le)).trans_lt hs.away
end Arch

end Chambers.Ascend.Dune
