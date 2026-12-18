import SkiesOrdinary261

/-! Uniform comparison in a neighborhood of the pole. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.TiltStep
abbrev Triple := ℝ×ℝ×ℝ
def size (x s b : ℝ) := Real.sqrt |x|+s+b
def chart : Set Triple := Icc (-1) 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
theorem size_near {x s b : ℝ} (hs : 0≤s) (hb : 0<b) :
    ∃v∈chart,size v.1 v.2.1 v.2.2=1 ∧
    x=(size x s b)^2*v.1 ∧ s=size x s b*v.2.1 ∧ b=size x s b*v.2.2 := by
  let d := size x s b
  have hv := Real.sqrt_nonneg |x|
  have hd : 0<d := add_pos_of_nonneg_of_pos (add_nonneg hv hs) hb
  have he : Real.sqrt |x|≤d := by unfold d size;linarith
  refine ⟨(x/d^2,s/d,b/d),⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · apply abs_le.mp
    rw [abs_div,abs_of_nonneg (sq_nonneg d)]
    apply (div_le_one (sq_pos_of_pos hd)).mpr
    rw [←Real.sq_sqrt (abs_nonneg x)]
    exact pow_le_pow_left₀ hv he _
  · exact ⟨div_nonneg hs hd.le,(div_le_one hd).mpr (by unfold d size;linarith)⟩
  · exact ⟨div_nonneg hb.le hd.le,(div_le_one hd).mpr (by unfold d size;linarith)⟩
  · change Real.sqrt |x/d^2|+s/d+b/d=1
    rw [abs_div,abs_of_nonneg (sq_nonneg d),Real.sqrt_div (abs_nonneg _),Real.sqrt_sq hd.le,←add_div,←add_div]
    exact div_self hd.ne'
  · exact (mul_div_cancel₀ _ (pow_ne_zero _ hd.ne')).symm
  · exact (mul_div_cancel₀ _ hd.ne').symm
  exact (mul_div_cancel₀ _ hd.ne').symm

structure Origin (r : Par) : Prop where
  hk : 1<k r
  hp : 0<p r
  hf : 0<F r
  hl : l r=1
  hc : C r=(k r+1)/2
  hm : m r=F r
theorem Origin.Ep {r : Par} (h : Origin r) : 0<E r := by
  simpa [E,pn,Fn,L,h.hl] using add_pos (mul_pos (zero_lt_one.trans h.hk) h.hp) h.hf

variable {ι : Type*} [TopologicalSpace ι] {i : ι}
variable {r : ι→Par} {b ratio x y s : ι→ℝ}
theorem uniform_pole (hr : ContinuousAt r i) (hb : ContinuousAt b i) (hη : ContinuousAt ratio i)
    (hx : ContinuousAt x i) (hy : ContinuousAt y i) (hs : ContinuousAt s i)
    (h : Origin (r i)) (hB : b i=0) (hc : ratio i=1) (hX : x i=0) (hY : y i= -1) (hS : s i=0) :
    ∀ᶠ j in 𝓝 i,0<b j → 0≤s j → 0<actual (r j) 0 (b j) (b j*ratio j) (x j) (y j) (s j) := by
  let d := fun j=>size (x j) (s j) (b j)
  have hd : ContinuousAt d i := by unfold d size;fun_prop
  have he : d i=0 := by simp [d,size,hB,hX,hS]
  have ha : ∀ᶠ j in 𝓝 i, ∀v∈chart,size v.1 v.2.1 v.2.2=1 →
      0<resolved (r j) v.2.2 (v.2.2*ratio j) v.1 (y j) v.2.1 (d j) := by
    have hi : IsCompact chart := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    apply hi.eventually_forall_of_forall_eventually
    intro v hv
    have hp : ContinuousAt (fun j:ι×Triple=>j.1) (i,v) := continuousAt_fst
    have hh : ContinuousAt (fun j:ι×Triple=>j.2.1) (i,v) := by fun_prop
    have ht : ContinuousAt (fun j:ι×Triple=>j.2.2.1) (i,v) := by fun_prop
    have hu : ContinuousAt (fun j:ι×Triple=>j.2.2.2) (i,v) := by fun_prop
    by_cases hn : size v.1 v.2.1 v.2.2=1
    · have hv' : 0<resolved (r i) v.2.2 (v.2.2*ratio i) v.1 (y i) v.2.1 (d i) := by
        rw [he,hc,mul_one,hY]
        exact pole_pos _ h.hk h.hp h.hf h.hl h.hc h.hm hv.2.2.1 hv.2.1.1 hn
      have hj := contPole (hr.comp_of_eq hp rfl) hu (hu.mul (hη.comp_of_eq hp rfl))
        hh (hy.comp_of_eq hp rfl) ht (hd.comp_of_eq hp rfl) h.Ep.ne'
      exact (continuousAt_const.eventually_lt hj hv').mono fun _ hj _=>hj
    have hm : ContinuousAt (fun j:ι×Triple=>size j.2.1 j.2.2.1 j.2.2.2) (i,v) := by unfold size;fun_prop
    exact (hm.eventually_ne hn).mono fun _ hh he=>(hh he).elim
  filter_upwards [ha] with j ha hb hs
  obtain ⟨v,hv,hn,hx,hs',hb'⟩ := size_near (x:=x j) hs hb
  change x j=(d j)^2*v.1 at hx
  change b j=d j*v.2.2 at hb'
  change s j=d j*v.2.1 at hs'
  rw [hx,hs',hb',mul_assoc,pole_id]
  exact mul_pos (pow_pos (add_pos_of_nonneg_of_pos (add_nonneg (Real.sqrt_nonneg _) hs) hb) _) (ha _ hv hn)
end Chambers.Skies.TiltStep