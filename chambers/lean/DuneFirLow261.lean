import DuneFirFunds261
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

def reserve (p:Params) (x:ℝ):= -p.k*p.θ*(1+x)^2-budget x*gapD p x
theorem enough (h:Sun p) (ha:0<gapD p a) (he:0<reserve p a):budget a<(rail p a).β:=by
  rw [rail,(Arch.zeros h (above h ha)).2]
  exact (lt_div_iff₀ ha).mpr (sub_pos.mp he)
theorem reserve_pos (h:Sun p) (ht:p.θ<0) (he:gapD p x=0) (hv:0<x):0<reserve p x:=by
  rw [reserve,he,mul_zero,sub_zero]
  exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos h.k_pos) ht) (sq_pos_of_pos (add_pos zero_lt_one hv))
def Stock (f:Coeff):=∃p,Big p ∧ Reach f p
theorem High.low (h:High p) (hr:Reach f p) (hq:p.q≤1/3):Stock f:=by
  have hu:port p≤2:=(div_le_iff₀ h.k_pos).mpr (by unfold Params.k;linarith)
  let a:=idx p
  have hv:2≤a:=(le_div_iff₀ h.left).mpr (by unfold Params.k;linarith)
  have ha:a<p.A:=(div_lt_iff₀ h.left).mpr (by linarith only [h.tail])
  have hz:gapD p a=0:=sub_eq_zero.mpr (mul_div_cancel₀ _ h.left.ne')
  have he:0<reserve p a:=reserve_pos h.toSun h.angle hz (by linarith)
  have hc:ContinuousAt (reserve p) a:=by unfold reserve budget gapD;fun_prop
  obtain ⟨x,hx,he⟩:=((show ∀ᶠx in 𝓝[>] a,x∈Ioo a p.A from Ioo_mem_nhdsGT ha).and
    ((hc.eventually_mem (Ioi_mem_nhds he)).filter_mono nhdsWithin_le_nhds)).exists
  have hd:0<gapD p x:=hz.symm.trans_lt (sub_lt_sub_right (mul_lt_mul_of_pos_left hx.1 h.left) _)
  have hs:5<(1+2*p.q)*(1+x):=by
    unfold gapD Params.k at hd;linarith only [hd,hv,hx.1]
  obtain ⟨hw,hr⟩:=h.lower hr hx.2.le ((hu.trans hv).trans hx.1.le) hd hs
  exact ⟨_,⟨hw,hv.trans_lt hx.1,show p.q≤1/2 by linarith,enough h.toSun hd he⟩,hr⟩
end Chambers.Ascend.Dune.Glade.Fir