import SpokeBands261
import CrowdUnfed261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Spoke
open Chambers.Affine Wheel
variable {f g : Coeff} {m n : Plane}

def Gone (f : Coeff) (n : Plane) := ∀ᶠ g in 𝓝 f, ¬Tests.At g n

theorem Double.away (h : Double f) (hn : n≠0) : Gone f n := by
  obtain ⟨a,ha⟩ := Zeros.branch_exists h.rotor.base h.det.ne'
  let F := fun z : Coeff => change Id2 (-a z) z
  have hc : ContinuousAt F f := change_contAt continuousAt_const ha.continuous.neg continuousAt_id id_pos.ne'
  have he : F f=f := by unfold F;rw [ha.start,neg_zero,change_id]
  have hi := hc.tendsto
  rw [he] at hi
  have ht := ha.continuous.eventually_ne (show a f≠n by rw [ha.start];exact hn.symm)
  filter_upwards [ha.solves,hi.eventually h.near,ht] with k hk hD hv hAt
  have hp := change_spec Id2 (-a k) k id_pos.ne'
  have he := hp.forward (a k)
  change vel k (a k)=0 at hk
  rw [act_id,add_neg_cancel,hk,act_zero] at he
  have hn := (hD he).same (hAt.push hp)
  rw [act_id,←sub_eq_add_neg,sub_eq_zero] at hn
  exact hv hn.symm

theorem Gone.transfer {M : Matrix2} {u : Plane} (h : Gone f n) (hm : determinant M≠0) :
    Gone (change M u f) (act M n+u) := by
  let g := change M u f
  let H := fun k => change (inv M) (-act (inv M) u) k
  have hi := inv_nondegenerate M hm
  have ht : ContinuousAt H g := change_contAt continuousAt_const continuousAt_const continuousAt_id hi
  have hu := ht.tendsto
  rw [show H g=f from change_inverse f hm] at hu
  filter_upwards [hu.eventually h] with k hk he
  apply hk
  have hv := he.push (change_spec (inv M) (-act (inv M) u) k hi)
  simpa only [act_add,inv_act _ _ hm,add_assoc,add_neg_cancel,add_zero] using hv

theorem Gone.empty (h : Gone f 0) (hr : Rotor f) (hd : 0<det f 0) (hs : SimpleZeros f)
    (hi : ¬badInfinity f) (K : Set Plane) (hk : Anchored f 0 K) : False := by
  have h₀ := h.self_of_nhds
  have ht : tr f 0≠0 := fun he => h₀ ⟨hr.base,hd,.inl ((field_trace _ _).trans he)⟩
  have hc : Continuous (fun g : Coeff => tr g 0) := by unfold tr;fun_prop
  have hv := (Wheel.nearby (leading_of_good_infinity hi) hs hd).and h
  have hw : ∀ᶠ d in 𝓝[>] (0:ℝ),0<d := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne ht with ht|ht
  · have he := (bias_limit f 1).eventually ((hc.continuousAt.eventually_lt_const ht).and hv)
    obtain ⟨d,hd',ht',⟨hf,hd''⟩,hg⟩ := (hw.and he).exists
    obtain ⟨G,hG,_,hS⟩ := (hk.guard hr hd).inner_orbit (mul_pos zero_lt_one hd') ht' hd'' hf
    exact hg ⟨(hr.biased _).base,hd'',.inr ⟨G,hG,hS⟩⟩
  have he := (bias_limit f (-1)).eventually ((hc.continuousAt.eventually_const_lt ht).and hv)
  obtain ⟨d,hd',ht',⟨hf,hd''⟩,hg⟩ := (hw.and he).exists
  obtain ⟨G,hG,_,hS⟩ := (hk.guard hr hd).source_orbit (mul_neg_of_neg_of_pos (by norm_num) hd') ht' hd'' hf
  exact hg ⟨(hr.biased _).base,hd'',.inr ⟨G,hG,hS⟩⟩
end Chambers.Spoke