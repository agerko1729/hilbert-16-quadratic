import SecUpContact261

/-! Uniform support for secants, obtained on a fixed
disk where the common angular speed is positive. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Up
open Chambers.Affine Wheel
variable {f g : Coeff} {K H : Set Plane} {u t s : ℝ}

theorem smaller (h : Guard f H) (k : Guard g K) (he : H⊆inner K) :
    closure (inner H)⊆closure (inner K) := by
  intro p hp
  apply subset_closure
  by_cases hn : p=0
  · rw [hn];exact k.origin
  obtain ⟨v,hv,s,hs,rfl⟩ := h.chord hp hn
  exact inner_scale (he hv.1) ⟨hs.1.le,hs.2⟩

theorem middle {a b c : ℝ} {p : Plane} (h : b∈Icc a c) (ha : 0<ht a p) (hc : 0<ht c p) :
    0<ht b p := by
  unfold ht at *
  rcases le_total 0 p.2 with he|he
  · linarith only [ha,mul_le_mul_of_nonneg_right h.1 he]
  linarith only [hc,mul_le_mul_of_nonpos_right h.2 he]

theorem move_out (h : s<t) (hk : ∀ p∈closure (inner K),0<ht ((env f t-env f s)/(t-s)) p) :
    Out (W f s) (W f t) K := by
  intro p hp
  let z:=(env f t-env f s)/(t-s)
  have he : (t-s)*z=env f t-env f s := mul_div_cancel₀ _ (sub_pos.mpr h).ne'
  refine ⟨(t-s)*ht z p,mul_pos (sub_pos.mpr h) (hk _ hp),?_⟩
  have hh : (t-s)*ht z p=t*(1-p.1)+env f t*p.2-(s*(1-p.1)+env f s*p.2) := by
    unfold ht;linear_combination p.2*he
  rw [hh,sub_smul]
  have hv := (vel_eq f (env f s) s p).symm.trans (vel_eq f (env f t) t p)
  unfold W
  rw [←add_sub_assoc,←hv,add_sub_cancel_right]

namespace Root
variable (h : Root f) (hK : Guard f K) (hk : RegularRim f K)
include h hK hk

theorem supporting (ht : 0≤t) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (t,t),∀ p∈loads f,cost w.2 p=env f w.2 → clear (W f w.1) K p.1 := by
  apply h.compact.eventually_forall_of_forall_eventually
  intro p hp
  let X:= (ℝ × ℝ) × Plane
  by_cases he : cost t p=env f t
  · have hc := h.clear_active ht ⟨hp,he⟩ (fun _ hu hv => hk.strict hK hu hv)
    have huv : Continuous (fun z : X => (W f z.1.1,z.2.1)) :=
      (h.contW.comp (continuous_fst.comp continuous_fst)).prodMk (continuous_fst.comp continuous_snd)
    have hw := (huv.tendsto ((t,t),p)).eventually (hc.near hK.compact_inner)
    filter_upwards [hw] with z hz _;exact hz
  have hc : Continuous (fun z : X => cost z.1.2 z.2-env f z.1.2) := by
    have hu := h.continuous_env
    unfold cost;fun_prop
  have hw := (hc.tendsto ((t,t),p)).eventually (eventually_ne_nhds (sub_ne_zero.mpr he))
  filter_upwards [hw] with z hz hh
  exact (hz (sub_eq_zero.mpr hh)).elim

theorem pressing (ht : 0≤t) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (t,t),w.1<w.2 → ∀ H, Guard (W f w.1) H →
      closure (inner H)⊆closure (inner K) → Out (W f w.1) (W f w.2) H := by
  have hh := h.supporting hK hk ht
  have hs : Tendsto (fun z : ℝ × ℝ => (z.1,z.1)) (𝓝 (t,t)) (𝓝 (t,t)) :=
    (continuous_fst.prodMk continuous_fst).tendsto (t,t)
  filter_upwards [hh,hs.eventually hh] with z hz hu he H hH hsub
  obtain ⟨p,hp⟩ := (h.maximum z.1).1
  obtain ⟨q,hq⟩ := (h.maximum z.2).1
  have h₁ : clear (W f z.1) H p.1 := fun _ hh => hu _ hp.1 hp.2 _ (hsub hh)
  have h₂ : clear (W f z.1) H q.1 := fun _ hh => hz _ hq.1 hq.2 _ (hsub hh)
  exact move_out he (fun _ hv => middle (h.secant he hp hq) (h₁.support hH _ hv) (h₂.support hH _ hv))

end Root
end Chambers.SecPair.Up
