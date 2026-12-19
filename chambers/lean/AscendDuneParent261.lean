import AscendDuneNurture261
import AscendDuneUnit261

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

theorem Good.parent (h:Good (param v)) (hv:v.2.2.2=0)
    (hc:Hopf.Clean (model (param v)) (vertex (param v)))
    (hd:Hopf.first (model (param v)) (vertex (param v))*sign b<0) : Nurture 1 b v := by
  have hr:=h.sheet hv
  obtain ⟨a,ha,hu,hz,_⟩ := Shelf.branch (b:=vertex (param v)) h.left h.pos hr.zero hr.positive
  have hm:0<(a v).2:=by rw [ha];exact h.pos
  have hn:=hc.near (Hopf.cubic hc.zero hc.trace hc.positive (left_ne_zero_of_mul hd.ne))
  rw [←ha] at hn hd
  filter_upwards [h.near,hz,hu.continuousAt.snd.eventually_mem (Ioi_mem_nhds hm),
    ((Shelf.works h.left).prodMk hu.continuousAt).eventually hn] with w hw hz hy hs hh
  rw [←Shelf.height_form,←height_eq hw.toSun.range] at hh
  have ht:=hw.heat hy hz hh
  rw [Ascend.trace] at ht
  have he:tr (model (param w)) (a w)*Hopf.first (model (param v)) (a v)<0:=by
    cases b
    · exact mul_neg_of_pos_of_neg ht (by simpa [sign] using hd)
    exact mul_neg_of_neg_of_pos ht (by simpa [sign] using hd)
  have hl := (evalu ..).symm.trans hz
  obtain ⟨hk,h₁⟩:=(hs hl).2 he
  exact hw.rig hy ⟨⟨hl,(side_mul _).mp ht⟩,hk,h₁⟩

namespace Balance
variable {t:Plane} {β:ℝ}
theorem nurse (h:t∈base b) (hg:Good (atP t β)) : Nurture 1 b (unit t β) := by
  let c:=atP t β
  have hl:Equal.Level c:=⟨hg.toSun,pole h,angle h,hg.away⟩
  have hr:=hg.rest hl.weak
  have hs:score c=c.q*(c.A-m₀ c)*c.β := by
    have hq:0<c.q:=hg.left
    rw [score,hl.tie]
    unfold m₀;field_simp;ring
  have hk:Hopf.first (model c) (vertex c)*sign b<0 := by
    apply neg_of_mul_neg_right _ (pow_pos hr.freq_pos 3).le
    rw [←mul_assoc,hr.first,hs]
    have hu:=mul_neg_of_pos_of_neg (mul_pos (mul_pos hg.pos hg.left) hg.away) (lean (β:=β) h)
    linarith only [hu]
  exact hg.parent rfl (Sheet.fresh hg rfl hl.tie (miss hl (stable h))) hk
end Balance
end Chambers.Ascend.Dune
