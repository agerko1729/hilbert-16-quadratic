import HoldBudget261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (w X D Box)
open Glide (K)
variable {f:Coeff} {P:Base} {r k l d c n a:ℝ}
def top (n c a:ℝ):=n+c/a+1
def reserve (n a:ℝ) (P:Base):=P.first-a*(P.d-n)
def fund (f:Coeff) (k l d c n a:ℝ):Set SetPoint:=shelf f k l d (top n c a) ∩
  {v| -c≤v.1.first ∧ -c≤reserve n a v.1}
theorem cfirst : Continuous (fun v:SetPoint=>v.1.first):=by
  unfold Base.first SecWeak.ell Base.a Base.b Base.h Base.d;fun_prop
theorem fund_compact (hd:0<d):IsCompact (fund f k l d c n a):=by
  have hc:Continuous (fun v:SetPoint=>reserve n a v.1):=cfirst.sub (continuous_const.mul (cd.sub continuous_const))
  exact (bound_shelf k l d (top n c a) hd).inter_right ((isClosed_le continuous_const cfirst).inter (isClosed_le continuous_const hc))
theorem room (h:-c≤reserve n a P) (ha:0<a) (hv:P.first≤0):P.d<top n c a:=by
  unfold reserve at h
  have hh:P.d-n≤c/a:=(le_div_iff₀ ha).mpr (by linarith only [h,hv])
  unfold top;linarith only [hh]
theorem holds (h:Box P r) (hb:Budget k d c n a) (hk:K P=k) (hf:-c≤P.first) (hs:-c≤reserve n a P):
    ∀ᶠ t in 𝓝[>] (0:ℝ),-c≤(curve P r (steer P r) t).first ∧ -c≤reserve n a (curve P r (steer P r) t):=by
  let B:=steer P r
  have hz:=curve0 B h.root
  have hd:=rate_first B h
  have hu:=improves hd (accelerates h)
  simp only [hz] at hu
  rcases lt_or_ge P.d n with hl|hl
  · have hh:∀ᶠ t in 𝓝[>] (0:ℝ),t<n-P.d:=(eventually_lt_nhds (sub_pos.mpr hl)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hu,hh] with t ht hv
    have he: (curve P r B t).d-n<0:=by rw [time_ride];linarith only [hv]
    exact ⟨hf.trans ht.le,by
      change -c≤(curve P r B t).first-a*((curve P r B t).d-n)
      linarith only [mul_neg_of_pos_of_neg hb.2.1 he,ht,hf]⟩
  have he:HasDerivAt (fun t=>reserve n a (curve P r B t)) (gain P B-a) 0:=by
    apply (hd.sub (((rateD (P:=P) (r:=r) B).sub_const n).const_mul a)).congr_deriv
    ring
  have hi:=improves he (sub_pos.mpr (hb.2.2 _ _ h hk hf hl))
  simp only [hz] at hi
  exact (hu.and hi).mono fun _ ht=>⟨hf.trans ht.1.le,hs.trans ht.2.le⟩
theorem next_point (hb:Budget k d c n a) (hp:(P,r)∈fund f k l d c n a) (h:Box P r):
    ∀ᶠt in 𝓝[>] (0:ℝ),ride P r (steer P r) t∈fund f k l d c n a:=by
  obtain ⟨⟨he,hk,hz,hd,_⟩,hf,hs⟩:=hp
  filter_upwards [he.forward _ h (pass h),holds h hb hk hf hs,self_mem_nhdsWithin] with t ht hv hy
  have hq:Edge f (ride P r (steer P r) t):=subset_closure ht
  have hd':d≤(curve P r (steer P r) t).d:=by rw [time_ride];exact hd.trans (le_add_of_nonneg_right (show 0<t from hy).le)
  exact ⟨⟨hq,(fixed ..).trans hk,hz,hd',(room hv.2 hb.2.1 ht.2.merit.le).le⟩,hv⟩
end Chambers.Sct.Hold