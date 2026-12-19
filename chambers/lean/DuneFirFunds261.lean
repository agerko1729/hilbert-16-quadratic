import DuneFirRail261
import AscendDuneArchAxis261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Glade.Fir
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Roof Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
local notation "idx" => FourCycles.One.index
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s a b:ℝ} {v:ChartZ}
open Arch (chart point port)
open Arch.Twig.Tie (Eligible)

def Q (p:Params):=1/(1+p.A)
def budget (a:ℝ):=(1+a)^4
structure Big (p:Params):Prop extends High p where
  tall:2<p.A
  small:p.q≤1/2
  paid:budget p.A<p.β

theorem ample (h:Sun p) (ha:2<p.A) (hq:Q p≤p.q):Equal.ceiling p≤budget p.A:=by
  have hu:=h.left
  have hv:=h.pos
  have hp:0<1+p.A:=by positivity
  have hd:1≤p.q*(1+p.A):=(div_le_iff₀ hp).mp hq
  have ht:0<p.t:=by unfold Params.t;positivity
  have hw:p.t≤1:=by unfold Params.t;apply (inv_le_one₀ (by positivity)).mpr;linarith
  have he:0≤p.A-1:=by linarith
  have hm:1+p.q≤2:=by linarith [h.right]
  have hn:p.A-1≤1+p.A:=by linarith
  have hk:(1+p.A)*p.t^2*((1+p.q)*(p.A-1))^2≤(1+p.A)*1^2*(2*(1+p.A))^2:=by gcongr
  have hr:1≤p.q*(1+p.A)*p.A:=by linarith only [mul_le_mul_of_nonneg_right hd hv.le,ha]
  unfold Equal.ceiling budget
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hk,mul_le_mul_of_nonneg_left hr (pow_pos hp 3).le]
theorem quiet (h:Big p):Arch.Quiet p:=by
  have hk:1/2≤p.k:=by unfold Params.k;linarith only [h.small]
  have hp:=h.toSun.gap
  have hc: -(1/2:ℝ)<p.C:=by linarith only [hp,mul_le_mul_of_nonpos_right hk h.down.le]
  have ht:p.C≤p.θ:=by
    have :=h.left
    have :=h.k_pos
    unfold Params.θ;exact le_add_of_nonneg_right (by positivity)
  have hv:(3:ℝ)^4≤budget p.A:=by unfold budget;gcongr;linarith only [h.tall]
  change 3*(-p.θ)≤p.β
  linarith only [hv,h.paid,ht,hc]
theorem solvent (h:Sun p) (hz:p.α=0) (ht:p.θ≤0) (ha:2<p.A) (hq:Q p≤p.q)
    (hb:budget p.A<p.β):Good p:=by
  have he:0<p.β:=lt_of_le_of_lt (by unfold budget;positivity) hb
  have hv:=Equal.high h ((ample h ha hq).trans_lt hb)
  rcases ht.eq_or_lt with hw|hw
  · exact (show Equal.Level p from ⟨h,hz,hw,he⟩).good hv
  exact Arch.bank ⟨h,hw,hz.le,he⟩ hz (fun y hy hn=>sub_neg.mp (hv _ hy hn))
theorem Big.bounds (h:Big p):0<Q p ∧ Q p<1/3 ∧ Q p<p.q:=by
  have he:0<1+p.A:=add_pos zero_lt_one h.pos
  have hu:=h.toHigh.tail
  unfold Params.k at hu
  refine ⟨div_pos zero_lt_one he,(div_lt_iff₀ he).mpr ?_,(div_lt_iff₀ he).mpr ?_⟩
  · linarith only [h.tall]
  linarith only [hu]
end Chambers.Ascend.Dune.Glade.Fir