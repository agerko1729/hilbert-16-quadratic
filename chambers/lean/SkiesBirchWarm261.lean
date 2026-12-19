import SkiesBirchPower261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Trine
variable {w:Data} {r:Pole w}
theorem power_ct (h:r.Shore) (hs:r.σ=1):ContinuousAt power w.f:=by
  have hd:2*(w.f 3-1)≠0:=by rw [(read_data h.h).1];exact (mul_pos (by norm_num) (sub_pos.mpr h.h.k)).ne'
  have hn:lP w.f≠0:=by rw [(pP h.h hs).1];exact r.nonzero h.h
  have hb:bP w.f≠0:=by rw [(pP h.h hs).2.2.1];exact h.ray.B_ne
  have hv:sP w.f≠0:=by rw [(a_eq h hs).2];exact h.ray.hs.ne'
  have hi (i:Fin 12):ContinuousAt (fun f:Coeff=>f i) w.f:=(continuous_apply i).continuousAt
  have h₁:ContinuousAt zP w.f:=by unfold zP;fun_prop (disch:=assumption)
  have h₂:ContinuousAt lP w.f:=((hi 3).mul h₁).add ((((hi 3).sub continuousAt_const).mul h₁).add (hi 4))
  have h₃:ContinuousAt qP w.f:=h₁.div h₂ hn
  have h₄:ContinuousAt hP w.f:=(((hi 1).mul h₁).add (hi 2)).neg.div h₂ hn
  have h₅:ContinuousAt bP w.f:=(((continuousAt_const.mul (hi 3)).mul h₃).sub (hi 3)).sub continuousAt_const
  have h₆:ContinuousAt dP w.f:=h₄.sub ((continuousAt_const.mul h₃).mul ((hi 1).add ((continuousAt_const.mul (hi 3)).mul h₄)))
  have h₇:ContinuousAt gP w.f:=(((((hi 3).mul (h₄.pow 2)).add ((hi 1).mul h₄)).add (hi 0)).sub h₁).neg
  have h₈:ContinuousAt aP w.f:=by unfold aP;fun_prop (disch:=assumption)
  have h₉:ContinuousAt sP w.f:=by unfold sP;fun_prop (disch:=assumption)
  unfold power;fun_prop (disch:=assumption)
theorem outside (h:w.Roots) (ht:0<tr w.f w.q) (hu:test w≤0) (hm:w.m<0) (he:power w.f<5):
    Fence.Strict (field w.f) w.q:=by
  by_contra hn
  obtain ⟨r,hr,hs,hi⟩:=Coast.Gust.serious h ht hu hm hn
  rw [power_eq hr hs] at he
  exact he.not_ge hi.strength
def Safe (z:Coeff×Plane):=∀w:Data,w.Roots→(w.f,w.q)=z→test w≤0→0<tr w.f w.q→Lifted 1 w
theorem warm (h:v.Installed p w) (hc:¬circuit w.f) (he:Focused.strength p<5):
    ∀ᶠz in 𝓝 (w.f,w.q),Safe z:=by
  have hh:power w.f<5:=by rw [power_eq h.coast rfl,h.coincide];exact he
  have hu:Continuous (fun z:Coeff×Plane=>z.1 4):=by fun_prop
  have hm:w.f 4<0:=(read_data h.h).2.1.trans_lt h.m
  have ht:Continuous (fun z:Coeff×Plane=>tr z.1 z.2^2-4*det z.1 z.2):=
    (Zeros.tr_continuous.pow 2).sub (continuous_const.mul Zeros.det_continuous)
  filter_upwards [continuousAt_fst.eventually ((power_ct h.coast rfl).eventually_lt_const hh),
    continuousAt_fst.eventually (Limit.simple_no_circuit h.h.regular_roots h.h.chart.infty.1 hc),
    hu.continuousAt.eventually_lt_const hm,ht.continuousAt.eventually_lt_const (sub_neg.mpr h.coast.ht)] with z hz hn hs hg u huv hu he hp
  subst z
  have hF:Turns u:=sub_neg.mp hg
  have hS:=outside huv hp he ((read_data huv).2.1.symm.trans_lt hs) hz
  exact raised huv hF one_ne_zero (by simpa using hp.le) (fun e=>(hp.ne' e).elim)
    (hS.clean.no_neutral (wraps huv hF)) hn
end Chambers.Skies.Median.Haven.Birch