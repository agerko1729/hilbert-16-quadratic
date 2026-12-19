import SurgeNegative261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
theorem stepD (u:Arc):HasDerivAt (step u.1) (0,1) u.2:=(hasDerivAt_const ..).prodMk (hasDerivAt_id' _)
def falling (f:Arc→ℝ) (u:Arc):=ContinuousAt f u ∧ deriv (fun t=>f (u.1,t)) u.2<0
theorem spread {f:Arc→ℝ} (h:ContDiffAt ℝ 1 f (r,0)) (hn:∀ᶠv in 𝓝 (r,(0:ℝ)),ContDiffAt ℝ 1 f v)
   (hd:deriv (f ∘ step r) 0<0):∀ᶠv in 𝓝 (r,(0:ℝ)),falling f v:=by
  have he (v:Arc) (hv:ContDiffAt ℝ 1 f v):deriv (f ∘ step v.1) v.2=fderiv ℝ f v (0,1):=
    ((hv.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _ (stepD v) rfl).deriv
  have hp:fderiv ℝ f (r,0) (0,1)<0:=(he (r,0) h) ▸ hd
  have ht:ContinuousAt (fun v=>fderiv ℝ f v (0,1)) (r,0):=(h.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  filter_upwards [hn,ht.eventually_lt_const hp] with v hc hd
  exact ⟨hc.continuousAt,(he v hc).trans_lt hd⟩
theorem sink {f:Arc→ℝ} (ht:0<t) (hf:∀s∈Icc 0 t,falling f (r,s)):f (r,t)<f (r,0):=by
  have hh:StrictAntiOn (fun s=>f (r,s)) (Icc 0 t):=by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    · intro s hs
      exact ((hf s hs).1.comp_of_eq (stepD (r,s)).continuousAt rfl).continuousWithinAt
    exact fun s hs=>(hf s (interior_subset hs)).2
  exact hh ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht
theorem drop (h:Area q C r):∀ᶠv in 𝓝 (r,(0:ℝ)),falling (X q C) v ∧ falling (size q C) v:=by
  have hc:Clear q C (r,0):=(start h.T h.zone).1
  have hh:=slopes h
  exact (spread hc.cX (hc.stable.mono fun _ h=>h.cX) ((derivatives q C r).1.deriv.trans_lt hh.2.1)).and
    (spread hc.csize (hc.stable.mono fun _ h=>h.csize) ((size_rate h).deriv.trans_lt hh.2.2))
theorem save (h:Area q C r):∀ᶠt in 𝓝[>] (0:ℝ),budget q (move q C (r,t))<budget q r:=by
  have hc:Clear q C (r,0):=(start h.T h.zone).1
  let f:=fun t=>tax q C (r,t)-budget q r
  have he:f 0=0:=by unfold f;rw [←invoice h.lo hc,begin h,sub_self]
  have hd:deriv f 0<0:=((cash h).sub_const (budget q r)).deriv.trans_lt
    (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr h.zone) _) (cheaper h))
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_neg hd he).filter_mono nhdsWithin_le_nhds,
    ((stepD (r,0)).continuousAt.eventually hc.stable).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hc hh
  rw [sign_neg (sub_neg.mpr (show 0<t from hh))] at ht
  change Clear q C (r,t) at hc
  rw [invoice h.lo hc]
  exact sub_neg.mp (sign_eq_neg_one_iff.mp ht)
end Sweep
end Chambers.Rock.Surge