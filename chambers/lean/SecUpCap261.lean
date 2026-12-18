import SecUpMove261

/-! The radial coefficient is the support function
of a compact family of lines. Differentiability at a
switch of the maximizing slope is unnecessary. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Up
open Chambers.Affine Wheel
variable {f : Coeff} {s t : ℝ} {p q : Plane}

def score (f : Coeff) (p : Plane) : Plane := (tangent f p/power f p,base f p/power f p)
def loads (f : Coeff) := insert (axis f,0) (score f '' Metric.sphere (0:Plane) 1)
def cost (t : ℝ) (p : Plane) := t*p.1-p.2
def env (f : Coeff) (t : ℝ) := sSup (cost t '' loads f)
def active (f : Coeff) (t : ℝ) (p : Plane) := p∈loads f ∧ cost t p=env f t
def W (f : Coeff) (t : ℝ) := moved f (env f t) t

theorem scale_score (hc : s≠0) : score f (s • p)=score f p := by
  unfold score
  rw [show power f (s • p)=s^2*power f p by simp [power];ring,
    show base f (s • p)=s^2*base f p by simp [base];ring,
    show tangent f (s • p)=s^2*tangent f p by simp [tangent];ring]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hc),mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem score_load (hp : p≠0) : score f p∈loads f := by
  right
  exact ⟨‖p‖⁻¹ • p,by simp [norm_smul,norm_ne_zero_iff.mpr hp],scale_score (inv_ne_zero (norm_ne_zero_iff.mpr hp))⟩

theorem cost_cont (t : ℝ) : Continuous (cost t) := by unfold cost;fun_prop

namespace Root
variable (h : Root f)
include h

theorem compact : IsCompact (loads f) := by
  apply IsCompact.insert
  apply (isCompact_sphere (0:Plane) 1).image_of_continuousOn
  intro p hp
  have hn : p≠0 := by intro he;rw [he] at hp;simp at hp
  have hu := (h.power hn).ne'
  unfold score
  apply ContinuousAt.continuousWithinAt
  have h₁ : Continuous (Up.tangent f) := by unfold Up.tangent;fun_prop
  have h₂ : Continuous (Up.power f) := by unfold Up.power;fun_prop
  have h₃ : Continuous (base f) := by unfold base;fun_prop
  exact (h₁.continuousAt.div h₂.continuousAt hu).prodMk (h₃.continuousAt.div h₂.continuousAt hu)

theorem maximum (t : ℝ) : (∃ p, active f t p) ∧ ∀ p∈loads f,cost t p≤env f t := by
  obtain ⟨y,hy⟩ := (h.compact.image (cost_cont t)).exists_isGreatest
    (show (cost t '' loads f).Nonempty from ⟨_,mem_image_of_mem _ (.inl rfl)⟩)
  have hh : env f t=y := hy.csSup_eq
  obtain ⟨p,hp,he⟩ := hy.1
  exact ⟨⟨p,hp,he.trans hh.symm⟩,fun p hp => hh.symm ▸ hy.2 (mem_image_of_mem _ hp)⟩

theorem continuous_env : Continuous (env f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨p,hp,he⟩ := (h.maximum t).1
    have hc : Continuous (fun t => cost t p) := by unfold cost;fun_prop
    filter_upwards [hc.continuousAt.eventually_const_lt (ha.trans_eq he.symm)] with u hu
    exact hu.trans_le ((h.maximum u).2 p hp)
  intro b hb
  have hh : ∀ᶠ u in 𝓝 t,∀ p∈loads f,cost u p<b := by
    apply h.compact.eventually_forall_of_forall_eventually
    intro p hp
    have hc : Continuous (fun z : ℝ × Plane => cost z.1 z.2) := by unfold cost;fun_prop
    exact (hc.tendsto (t,p)).eventually (eventually_lt_nhds (((h.maximum t).2 p hp).trans_lt hb))
  filter_upwards [hh] with u hu
  obtain ⟨p,hp,he⟩ := (h.maximum u).1
  rw [←he];exact hu _ hp

theorem contW : Continuous (W f) := (move_cont f).comp (h.continuous_env.prodMk continuous_id)
theorem high (t : ℝ) : axis f*t≤env f t := by
  have he := (h.maximum t).2 (axis f,0) (.inl rfl)
  simpa [cost,mul_comm] using he

theorem gap_cost (z s t : ℝ) : gap f s t (z,1)=Up.power f (z,1)*(s-cost t (score f (z,1))) := by
  have hn := (h.power (p:=(z,1)) (by simp)).ne'
  unfold gap cost score
  field_simp;ring

theorem safe (t z : ℝ) : 0≤gap f (env f t) t (z,1) := by
  rw [h.gap_cost]
  exact mul_nonneg (h.power (by simp)).le (sub_nonneg.mpr ((h.maximum t).2 _ (score_load (by simp))))

theorem strict (ht : env f t<s) (z : ℝ) : 0<gap f s t (z,1) := by
  rw [h.gap_cost]
  exact mul_pos (h.power (by simp)) (sub_pos.mpr (((h.maximum t).2 _ (score_load (by simp))).trans_lt ht))

theorem secant (ht : s<t) (hp : active f s p) (hq : active f t q) :
    (env f t-env f s)/(t-s)∈Icc p.1 q.1 := by
  rw [mem_Icc,le_div_iff₀ (sub_pos.mpr ht),div_le_iff₀ (sub_pos.mpr ht)]
  have h₁ := (h.maximum s).2 q hq.1
  have h₂ := (h.maximum t).2 p hp.1
  have he := hp.2
  have he' := hq.2
  unfold cost at *
  constructor <;> linarith only [he,he',h₁,h₂]

end Root
end Chambers.SecPair.Up
