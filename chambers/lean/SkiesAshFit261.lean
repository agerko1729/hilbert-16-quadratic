import SkiesAshWalk261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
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
open Larch (Bank Proper Sap Grove)

namespace March
variable {a:ℝ}

def root (z:Patch):=Real.sqrt (1+4*(1-z.1.1)*z.1.2)
def fac (z:Patch):=1-(1-2*z.1.1)*root z
def num (z:Patch):=(1+root z)/fac z
variable {z:Patch}
theorem times (h:Sun (form z)):0<root z∧root z<1∧0<fac z:=by
  have hs:0<root z:=Real.sqrt_pos.mpr h.gap
  have he:(root z)^2=1+4*(1-z.1.1)*z.1.2:=Real.sq_sqrt h.gap.le
  have hl:root z<1:=by
    have hd:(1-z.1.1)*z.1.2<0:=mul_neg_of_pos_of_neg h.k_pos h.down
    nlinarith only [he,hd]
  refine ⟨hs,hl,?_⟩
  unfold fac
  linarith only [hl,mul_pos (show 0<z.1.1 from h.left) hs]
def fitted (v:Deck) (z:Patch) (h:Sun (form z)):Deck:=⟨num z,z.1.1,v.s,by
  apply (lt_div_iff₀ (times h).2.2).mpr
  unfold fac
  linarith only [mul_pos (show 0<1-z.1.1 from h.k_pos) (times h).1],h.left,by
  rw [num,div_mul_eq_mul_div,div_lt_one (times h).2.2]
  unfold fac
  linarith only [mul_pos (show 0<1-z.1.1 from h.k_pos) (sub_pos.mpr (times h).2.1)],v.hs⟩
def matchAt (v:Deck) (z:Patch):Deck:=by classical exact if h:Sun (form z) then fitted v z h else v
theorem ok (v:Deck) (h:Sun (form z)):(matchAt v z).fit (form z):=by
  rw [matchAt,dite_eq_left h]
  let w:=fitted v z h
  have hg:fac z≠0:=(times h).2.2.ne'
  have hu:(root z)^2=1+4*(1-z.1.1)*z.1.2:=Real.sq_sqrt h.gap.le
  refine ⟨rfl,(div_eq_iff (pow_ne_zero 2 w.negative.ne)).mpr ?_⟩
  change num z*(num z*z.1.1-1)=z.1.2*(2*num z*z.1.1-num z-1)^2
  unfold num;field_simp;unfold fac
  linear_combination (1-z.1.1)*hu
theorem match_eq (h:Sun (form z)) (hf:v.fit (form z)):matchAt v z=v:=by
  rw [matchAt,dite_eq_left h]
  have hb:=v.negative
  have hu:root z=(v.K-1)/(-v.B):=by
    apply (sq_eq_sq₀ (times h).1.le (div_pos (sub_pos.mpr v.k) (neg_pos.mpr hb)).le).mp
    change Real.sqrt (1+4*(form z).k*(form z).C)^2=_
    rw [Real.sq_sqrt h.gap.le,Params.k,←hf.1,←hf.2]
    field_simp [hb.ne]
    unfold Deck.B Deck.C;ring
  have he:num z=v.K:=by
    apply (div_eq_iff (times h).2.2.ne').mpr
    rw [fac,hu,show z.1.1=v.q from hf.1.symm];field_simp [hb.ne]
    unfold Deck.B;ring
  have hs:z.1.1=v.q:=hf.1.symm
  cases v;unfold fitted;congr 1
theorem near (h:Sun (form z)):∀ᶠ t in 𝓝 z,Sun (form t):=by
  have hq:Continuous (fun z:Patch=>z.1.1):=by fun_prop
  have ha:Continuous (fun z:Patch=>z.2.1):=by fun_prop
  have hc:Continuous (fun z:Patch=>z.1.2):=by fun_prop
  have hg:Continuous (fun z:Patch=>1+4*(1-z.1.1)*z.1.2):=by fun_prop
  filter_upwards [ha.continuousAt.eventually_const_lt h.pos,hq.continuousAt.eventually_const_lt h.left,
    hq.continuousAt.eventually_lt_const h.right,hc.continuousAt.eventually_lt_const h.down,
    hg.continuousAt.eventually_const_lt h.gap] with t a b c d e
  exact ⟨a,b,c,d,e⟩
theorem flow (v:Deck) (h:Sun (form z)):Deck.Flow (matchAt v) id z:=by
  have hg:ContinuousAt num z:=by
    have he:Continuous root:=by unfold root;fun_prop
    have hh:Continuous fac:=by unfold fac;fun_prop
    exact (continuous_const.add he).continuousAt.div hh.continuousAt (times h).2.2.ne'
  have hp:ContinuousAt (fun z:Patch=>z.1.1) z:=by fun_prop
  refine ⟨hg.congr_of_eventuallyEq ?_,hp.congr_of_eventuallyEq ?_,(continuousAt_const (y:=v.s)).congr_of_eventuallyEq ?_,continuousAt_id⟩
  all_goals filter_upwards [near h] with t ht
  all_goals simp only [matchAt,dite_eq_left ht,fitted]
end March
end Chambers.Skies.Median.Haven.Ash