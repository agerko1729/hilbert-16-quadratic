import SurgeDirect261
import SurgeMinimum261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}

def expense (q:ℝ) (r s:Slice):=changeCost r s+(5*K r-1)*fund q*K s
theorem valuation (s:Slice):HasDerivAt (fun t=>budget q (road r s t)) ((K r-1)^3*expense q r s) 0:=by
  have ha:= (hasDerivAt_id' (0:ℝ)).mul_const (a s) |>.const_add (a r)
  have hb:= (hasDerivAt_id' (0:ℝ)).mul_const (K s) |>.const_add (K r)
  convert (ha.add (hb.mul_const (fund q))).mul ((hb.sub_const 1).pow 4) using 1 <;>
    first | rfl | simp [expense,changeCost];ring
theorem discount (h:Area q C r):expense q r (contact q C r)<0:=by
  have hh:=h.jump (N:=1) zero_lt_one
  have hd:K (contact q C r)<0:=by change -1*k q r 1<0;linarith only [hh]
  exact add_neg (contact_price h) (mul_neg_of_pos_of_neg (mul_pos (by linarith only [h.three]) h.fund) hd)
theorem cuts (h:Area q C r):∀ᶠt in 𝓝[>] (0:ℝ),budget q (road r (contact q C r) t)<budget q r:=by
  let f:=fun t=>budget q (road r (contact q C r) t)-budget q r
  have he:f 0=0:=by simp [f]
  have hd:deriv f 0<0:=((valuation _).sub_const (budget q r)).deriv.trans_lt
    (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr h.zone) _) (discount h))
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_neg hd he).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hh
  rw [sign_neg (sub_neg.mpr (show 0<t from hh))] at ht
  exact sub_neg.mp (sign_eq_neg_one_iff.mp ht)
end Chambers.Rock.Surge