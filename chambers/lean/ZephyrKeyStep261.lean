import ZephyrKey261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Lane
open Sheet
open Stream.Rill (Seed)
def B:ℝ:=(Equal.pair false).β
theorem bias_pos:0<B:=(Equal.level false).away
def bias (t:ℝ):=B*t/(2-t)^2
def turn (t:ℝ):=param (Dune.move key (bias t))
def line (t:ℝ):=Arch.chart (turn t) (1-t) B
theorem first:line 0=key:=by
  have h:turn 0=Equal.pair false:=by simp [turn,bias,key,Sheet.root]
  unfold line
  rw [h,sub_zero]
  exact Arch.origin (Equal.rest false)
theorem reg:Tendsto line (𝓝 0) (𝓝 key):=by
  rw [←first]
  apply ContinuousAt.tendsto
  have h:(key.1.1:ℝ)=1/2:=rfl
  unfold line
  simp only [Arch.chart,turn,Dune.move,Params.t,Shelf.form,bias,h]
  fun_prop (disch:=norm_num)
theorem positive (ht:0<x) (he:x<1) (hw:Good (param (line x))):line x∈marks:=by
  let p:=param (line x)
  have hv:0<1-x:=sub_pos.mpr he
  have hk:Sun (turn x):=⟨(Sheet.tip false).good.pos,hw.left,hw.right,hw.down,hw.gap⟩
  have hs:p.α=0∧p.β=B:=Arch.zeros hk hv
  have hq:p.q=1/2:=rfl
  have ha:p.A=1-x:=rfl
  have hf:p.θ=bias x:=by
    change (turn x).θ=_
    rw [turn,move_angle,show (param key).θ=0 from (Sheet.tip false).tie,zero_add]
  have hlt:0<2-x:=by linarith only [he]
  have hpos:0<p.θ:=by rw [hf,bias];exact div_pos (mul_pos bias_pos ht) (sq_pos_of_pos hlt)
  have hb:Ascend.score p=0:=by
    rw [Ascend.score,ha,Params.k,hq,hf,hs.2,bias]
    field_simp;ring
  have hu:Focused.strength p<5:=by rw [Focused.strength,hq,ha];linarith only [ht]
  exact ⟨⟨hw.toSun,hpos,hs.1,hw.away,hb,hu⟩,hw⟩
theorem freq:∃ᶠv in 𝓝 key,v∈marks:=by
  apply reg.frequently
  have hk:Good (param key):=(tip false).good
  exact ((sign_freq false).and_eventually ((show ∀ᶠt:ℝ in 𝓝 0,t<1 from Iio_mem_nhds zero_lt_one).and (reg.eventually hk.near))).mono
    (fun _ hz=>positive hz.1 hz.2.1 hz.2.2)
end Lane

end Zephyr
end Chambers.Ascend.Dune
