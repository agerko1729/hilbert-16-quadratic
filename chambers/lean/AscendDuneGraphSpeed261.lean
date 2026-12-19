import AscendDuneFormula261
import AscendDuneRecede261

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
open Duets (Limits Free Stem)
variable {R : ℝ}
namespace Stream.Graph
open Bautin.Sky (Lee off dip res)
variable {t l s:ℝ}

local notation "dip" => Bautin.Sky.dip

def r (u:Flight c) (y:ℝ) := off c+y*u.tangent y
def rD (u:Flight c) (y:ℝ) :=u.tangent y+u.ratioTerm y
def B (c:Params) (s:ℝ) := c.q*s^2+(1-c.A)*s+c.j-dip c
def V (c:Params) (s y:ℝ) := c.C*y^2+(c.e+s)*y+B c s-(1+2*c.q)*dip c*(s-off c)/y
def Q (u:Flight c) (y:ℝ) := Flight.run c (u.tangent y) y
theorem rate (u:Flight c) (hy:0<y):HasDerivAt (r u) (rD u y) y :=by
  apply ((((hasDerivAt_id' y).fun_mul (u.tangent_rate hy)).const_add (off c))).congr_deriv
  unfold rD;field_simp
theorem run_eq (u:Flight c) (y:ℝ):Q u y=y*r u y+c.q*dip c:=by
  have hq:=u.good.positive
  unfold Q r Flight.run Bautin.Sky.dip;field_simp;ring
theorem velocity (u:Flight c) (hy:0<y):Q u y*rD u y=V c (r u y) y:=by
  have he:u.ratioTerm y*Q u y=res c (u.tangent y) y:=div_mul_cancel₀ _ (u.run_pos hy).ne'
  unfold rD
  rw [mul_add,mul_comm (Q u y) (u.ratioTerm y),he]
  unfold V B Q r Flight.run res Params.k
  field_simp;ring

theorem value (h:Rest c) : B c (off c)=c.A*(c.β-c.C+c.q^2*c.t^2/(1+c.q)):=by
  have ha:=h.pos
  have hq:=h.left
  have he:=h.flat
  unfold B off Bautin.Sky.dip Bautin.Sky.g Params.β
  dsimp [Params.R,Params.xNull,Params.t] at he ⊢
  field_simp at he ⊢
  linear_combination (1+c.q)*he
theorem positive (h:Rest c) : 0<B c (off c):=by
  rw [value h]
  have ha:=h.pos
  have hc:=sub_pos.mpr (h.down.trans h.away)
  have hq:=h.left
  positivity
theorem low (u:Flight c) (h:Rest c) : ∀ᶠy in 𝓝[>] (0:ℝ),off c<r u y:=by
  have hq:=u.good.positive
  have hg:=u.good.force
  have ha:0<dip c:=by unfold Bautin.Sky.dip;positivity
  have hi:0<u.firstValue:=by
    have hv:=positive h
    unfold B at hv
    exact div_pos (by linarith only [hv]) (by positivity)
  filter_upwards [u.tangent_low.eventually (Ioi_mem_nhds hi),eventually_mem_nhdsWithin] with y hh hy
  exact lt_add_of_pos_right _ (mul_pos hy hh)
theorem first (u:Flight c) : Tendsto (r u) (𝓝[>] 0) (𝓝 (off c)):=by
  have h:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  unfold r
  simpa only [zero_mul,add_zero,id_eq] using (h.mul u.tangent_low).const_add (off c)
theorem high (u:Flight c) : Tendsto (r u) atTop atTop:=by
  have hh:0<Bautin.Sky.slope u.b:=(u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).1
  exact tendsto_atTop.mpr (fun a=>by
    filter_upwards [u.end_high.eventually (Ioi_mem_nhds (half_lt_self hh)),
      eventually_gt_atTop ((a-off c)/(Bautin.Sky.slope u.b/2)),eventually_gt_atTop (0:ℝ)] with y hv hx hy
    rw [div_lt_iff₀ (half_pos hh)] at hx
    unfold r;linarith only [hx,mul_lt_mul_of_pos_left hv hy])
end Stream.Graph

end Chambers.Ascend.Dune
