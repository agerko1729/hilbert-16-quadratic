import HoldReceipt261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (w X D Box)
open Glide (K)
variable {P:Base} {r k d c M:ℝ}
theorem accelerates (h:Box P r) : 0<gain P (steer P r) :=
  pos_of_mul_pos_right (h.ticks.trans_le (speed h)) (by positivity)
def Budget (k d c n a:ℝ):=d≤n ∧ 0<a ∧ ∀(P:Base)(r:ℝ), Box P r → K P=k →
  -c≤P.first → n≤P.d → a<gain P (steer P r)
theorem budget (hk:k≠ -1):∃n a, Budget k d c n a := by
  rcases lt_or_gt_of_ne hk with hn|hn
  · let b:= -(k+1)
    have hb:0<b:=by unfold b;linarith only [hn]
    refine ⟨max d (max |k| (2*c/b)),b/8,le_max_left ..,by positivity,?_⟩
    intro P r h he hf ht
    have hd:|k|≤P.d:=(le_max_left ..).trans ((le_max_right ..).trans ht)
    have hc:2*c/b≤P.d:=(le_max_right ..).trans ((le_max_right ..).trans ht)
    have hy:2*c≤ -(K P+1)*P.d:=by rw [he,mul_comm _ P.d];exact (div_le_iff₀ hb).mp hc
    obtain ⟨hg,hu⟩:=(shut h).big hf hy (he.symm ▸ hd)
    rw [he] at hg
    have hj:=mul_le_mul_of_nonneg_right hu (accelerates h).le
    have hh:meter P≤(1+(X P)^2)*gain P (steer P r):=speed h
    change b≤2*meter P at hg
    linarith only [hg,hj,hh,hb]
  let b:=min (1:ℝ) (1+k)
  have hb:0<b:=lt_min zero_lt_one (by linarith only [hn])
  let H:=k^2*(k+3)/b
  refine ⟨max d (H+1),1,le_max_left ..,zero_lt_one,?_⟩
  intro P r h he _ ht
  have hy: -1<K P:=he.symm ▸ hn
  have hg:=(shut h).pause hy
  rw [he] at hg
  have hu:P.d^2≤H:=(le_div_iff₀ hb).mpr hg
  have hv:H+1≤P.d:=(le_max_right ..).trans ht
  linarith only [hu,hv,sq_nonneg (P.d-1/2)]

def saved (M:ℝ) (v:SetPoint):=Real.exp (M*v.1.d)*stock v
theorem csaved : Continuous (saved M):=
  (Real.continuous_exp.comp (continuous_const.mul cd)).mul cstock
theorem improves {F:ℝ→ℝ} {d:ℝ} (h:HasDerivAt F d 0) (hd:0<d):∀ᶠ t in 𝓝[>] (0:ℝ),F 0<F t:=by
  have hh:=h.tendsto_slope_zero_right
  simp only [zero_add,smul_eq_mul] at hh
  filter_upwards [hh.eventually (eventually_gt_nhds hd),self_mem_nhdsWithin] with t ht hp
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr (show 0<t from hp).le))
theorem earns (h:Box P r) (hv:0<M+tax P r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), saved M (P,r)<saved M (ride P r (steer P r) t):=by
  let B:=steer P r
  have hd:=rateD (P:=P) (r:=r) B
  have hu:HasDerivAt (fun t=>saved M (ride P r B t))
      (Real.exp (M*P.d)*((M+tax P r)*stock (P,r)-w P r*D P*P.first)) 0:=by
    apply (((hd.const_mul M).exp).mul (rate_stock h)).congr_deriv
    simp only [curve0 B h.root,ride0 _ h.root];ring
  have he:=mul_pos (Real.exp_pos (M*P.d)) (sub_pos.mpr ((mul_neg_of_pos_of_neg (mul_pos h.width h.disc) h.merit).trans
    (mul_pos hv (stock_pos h))))
  simpa only [ride0 _ h.root] using improves hu he
end Chambers.Sct.Hold