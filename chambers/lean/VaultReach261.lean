import VaultTube261
import VaultHeight261
open Set
noncomputable section
namespace Chambers.Fence.Vault
open Chambers.Fence.Fact (Shape)
open Fact.Shape (mix mix_pos)
variable {q a r d f Q A R : ℝ}
theorem Cloud.lift (h : Cloud q a r) (hw : Warm (shape q a r d)) (hh : d≤f) :
    Reach (shape q a r d) (shape q a r f) := by
  refine tube (fun t => shape q a r (mix d f t)) (by simp [mix]) (by simp [mix]) ?_ ?_
  · intro t ht
    refine h.raise (d:=d) hw.right ?_ hw
    unfold mix;linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hh)]
  intro t _
  exact motion continuousAt_const continuousAt_const continuousAt_const (by unfold mix;fun_prop) h.lo.ne'

def top (q a r : ℝ) := shape q a r (height q a)
theorem Cloud.access (h : Cloud q a r) (hw : Warm (shape q a r d)) :
    Reach (shape q a r d) (top q a r) := by
  rcases le_total d (height q a) with hx|hx
  · exact h.lift hw hx
  exact (h.lift (h.summit le_rfl) hx).symm

theorem Cloud.middle (h : Cloud q a r) (k : Cloud Q A R) {t : ℝ} (ht : t∈Icc 0 1) :
    Cloud (mix q Q t) (mix a A t) (mix r R t) := by
  refine ⟨mix_pos h.lo k.lo ht,?_,mix_pos h.climb k.climb ht,?_⟩
  · have he := mix_pos (sub_pos.mpr h.hi) (sub_pos.mpr k.hi) ht
    unfold mix at he ⊢;linarith only [he]
  have he := mix_pos (sub_pos.mpr h.size) (sub_pos.mpr k.size) ht
  unfold mix at he ⊢;linarith only [he]

theorem Cloud.cross (h : Cloud q a r) (k : Cloud Q A R) :
    Reach (top q a r) (top Q A R) := by
  let u := mix q Q
  let v := mix a A
  let w := mix r R
  refine tube (fun t => top (u t) (v t) (w t)) (by simp [u,v,w,mix]) (by simp [u,v,w,mix]) ?_ ?_
  · exact fun _ ht => (h.middle k ht).summit le_rfl
  intro t ht
  have hg := h.middle k ht
  have hq : 0<u t := hg.lo
  have hb : 0<1-u t := sub_pos.mpr hg.hi
  have ha : 0<v t := hg.climb
  have hu : ContinuousAt u t := by unfold u mix;fun_prop
  have hv : ContinuousAt v t := by unfold v mix;fun_prop
  have hw : ContinuousAt w t := by unfold w mix;fun_prop
  exact motion hu hv hw (by unfold height;fun_prop (disch:=positivity)) hq.ne'

theorem Warm.join {u v : Shape} (hu : Warm u) (hv : Warm v) : Reach u v := by
  obtain ⟨q,a,r,h,he⟩ := hu.unpack
  obtain ⟨Q,A,R,k,hf⟩ := hv.unpack
  have h' : Warm (shape q a r u.D) := by rw [he];exact hu
  have k' : Warm (shape Q A R v.D) := by rw [hf];exact hv
  have ht := (h.access h').trans ((h.cross k).trans (k.access k').symm)
  rwa [he,hf] at ht
end Chambers.Fence.Vault