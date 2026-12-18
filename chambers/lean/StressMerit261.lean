import StressRates261
import StressWalk261
/-! Compact bounds on fixed-divergence slices. A
continuous derivative strictly inward at zeros admits
a uniform logarithmic lower bound. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias)
abbrev Par := SecPair.Base
variable {P : Par} {X : Type*} [TopologicalSpace X] {K : Set X} {V H : X→ℝ} {R T : ℝ}
def space (R T : ℝ) := {P : Par | Box P ∧ R≤P.d ∧ bias P=T}
theorem cont_a : Continuous a := by unfold a SecWeak.A x u r v;fun_prop
theorem cont_rad : Continuous W₀ := by unfold W₀;exact (continuous_const.sub cont_a).sub continuous_fst.snd
theorem cont_gap : Continuous gap := by unfold gap u x;fun_prop
theorem cont_bias : Continuous bias := by unfold bias;exact (continuous_const.sub cont_a).sub (continuous_const.mul continuous_snd.snd)
theorem closed (ht : 0<T) (hu : T<3) : IsClosed (space R T) := by
  have he : space R T={P | 0≤P.a}∩{P | 0≤W₀ P}∩{P | 0≤gap P}∩{P | 0≤landing P}∩
      {P | P.d≤0}∩{P | P.r≤0}∩{P | 0≤P.first}∩{P | R≤P.d}∩{P | bias P=T} := by
    ext Q;constructor
    · rintro ⟨h,h₁,h₂⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨h.up,h.width⟩,h.angle⟩,h.seat⟩,h.trace⟩,h.other⟩,h.first⟩,h₁⟩,h₂⟩
    rintro ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,hi⟩
    exact ⟨⟨ha,hb,hc,hd,he,hf,hg,lt_of_lt_of_eq ht hi.symm,hi.trans_lt hu⟩,hh,hi⟩
  rw [he]
  repeat' apply IsClosed.inter
  · exact isClosed_le continuous_const cont_a
  · exact isClosed_le continuous_const cont_rad
  · exact isClosed_le continuous_const cont_gap
  · exact isClosed_le continuous_const cont_seat
  · exact isClosed_le cont_trace continuous_const
  · exact isClosed_le continuous_snd.fst continuous_const
  · exact isClosed_le continuous_const cont_first
  · exact isClosed_le continuous_const cont_trace
  · exact isClosed_eq cont_bias continuous_const

theorem compact (ht : 0<T) (hu : T<3) : IsCompact (space R T) := by
  let U : Set Par := (Icc (-2) 2 ×ˢ Icc 0 1) ×ˢ (Icc (R-2) 0 ×ˢ Icc (-2) 1)
  have hs : IsCompact U := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  apply hs.of_isClosed_subset (closed ht hu)
  rintro P ⟨h,hd,he⟩
  have hw:=h.width
  unfold W₀ at hw
  unfold bias at he
  have hb : R-2≤P.r := by unfold d at hd;linarith only [hd,h.xi_range.2]
  have hc : P.v∈Icc (-2:ℝ) 1:=by constructor <;> linarith only [hw,he,h.up,h.low,ht,hu]
  exact ⟨⟨h.xi_range,h.low,h.high⟩,⟨hb,h.other⟩,hc⟩

def Bound (K : Set X) (V H : X→ℝ) := ∃C:ℝ,∀p∈K,0≤H p+C*V p

theorem bound (hk : IsCompact K) (hV : ContinuousOn V K) (hH : ContinuousOn H K)
    (hv : ∀p∈K,0≤V p) (hh : ∀p∈K,V p=0 → 0<H p) : Bound K V H := by
  have hd (p) (hp : p∈K) : 0<max (V p) (H p) := by
    rcases (hv p hp).eq_or_lt with he|he
    · exact (hh _ hp he.symm).trans_le (le_max_right ..)
    exact he.trans_le (le_max_left ..)
  have hm : ContinuousOn (fun p=>max (V p) (H p)) K := by fun_prop
  obtain ⟨c,hc⟩:=(hk.image_of_continuousOn (hH.neg.div hm (fun p hp=>(hd p hp).ne'))).bddAbove
  refine ⟨max c 0,fun p hp=>?_⟩
  rcases le_total 0 (H p) with h|h
  · exact add_nonneg h (mul_nonneg (le_max_right ..) (hv _ hp))
  have h₁ : -H p/max (V p) (H p)≤max c 0 := (hc (mem_image_of_mem _ hp)).trans (le_max_left ..)
  rw [div_le_iff₀ (hd _ hp),max_eq_left (h.trans (hv p hp))] at h₁
  linarith only [h₁]

theorem bounded_factor {F : X→ℝ} (hk : IsCompact K) (hf : ContinuousOn F K)
    (hv : ∀p∈K,0≤V p) (he : ∀p∈K,H p=V p*F p) : Bound K V H := by
  obtain ⟨c,hc⟩:=(hk.image_of_continuousOn hf).bddBelow
  refine ⟨-c,fun p hp=>?_⟩
  have hh:=mul_le_mul_of_nonneg_left (hc (mem_image_of_mem F hp)) (hv _ hp)
  rw [he _ hp];linarith only [hh]

omit [TopologicalSpace X] in
theorem Bound.prod {G I : X→ℝ} (h : Bound K V H) (k : Bound K G I)
    (hv : ∀p∈K,0≤V p) (hg : ∀p∈K,0≤G p) : Bound K (fun p=>V p*G p) (fun p=>H p*G p+V p*I p) := by
  obtain ⟨a,ha⟩:=h
  obtain ⟨b,hb⟩:=k
  refine ⟨a+b,fun p hp=>?_⟩
  linarith only [mul_nonneg (ha _ hp) (hg _ hp),mul_nonneg (hv _ hp) (hb _ hp)]

def weight (c : ℝ) (V : Par→ℝ) (P : Par) := Real.exp (c*P.d)*V P
theorem continuous_weight {V : Par→ℝ} (c : ℝ) (h : Continuous V) : Continuous (weight c V) :=
  ((Real.continuous_exp.comp (continuous_const.mul cont_trace)).mul h)
theorem weighted {V : Par→ℝ} {v c : ℝ} {s : Diff}
    (h : HasDerivAt (fun t=>V (line P s t)) v 0) (hs : s.C=1) :
    HasDerivAt (fun t=>weight c V (line P s t)) (Real.exp (c*P.d)*(v+c*V P)) 0 := by
  apply ((((vary_trace P s).const_mul c).exp).mul h).congr_deriv
  simp only [start,hs];ring

theorem up_if {F : ℝ→ℝ} {d : ℝ} (h : HasDerivAt F d 0) (hd : 0<d) :
    ∀ᶠt in 𝓝[>] (0:ℝ),F 0<F t := by
  simpa only [Pi.neg_apply,neg_lt_neg_iff] using less_right (h.neg.deriv.trans_lt (neg_neg_of_pos hd))
theorem down_if {F : ℝ→ℝ} {d : ℝ} (h : HasDerivAt F d 0) (hd : d<0) :
    ∀ᶠt in 𝓝[>] (0:ℝ),F 0<F (-t) := by
  have he : HasDerivAt (fun t=>F (-t)) (-d) 0 := by
    have hk : HasDerivAt F d (-(0:ℝ)) := by rw [neg_zero];exact h
    apply (hk.comp 0 (hasDerivAt_id' (0:ℝ)).neg).congr_deriv;ring
  simpa only [neg_zero] using up_if he (neg_pos.mpr hd)
end Chambers.Fence.Crowd.Stress
