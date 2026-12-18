import Solution261
import Mathlib.Topology.Ultrafilter

/-! A minimum argument for compactified backward orbits.
A boundary with a negative logarithmic rate near the forward
destination of every boundary trajectory is inaccessible in
backward time. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
variable {f : Coeff} {z x : ℝ → Space} {a b C : ℝ} {S : Set Space}

theorem interval_bound {F D : ℝ → ℝ} (h : ∀ t, HasDerivAt F (D t) t) (ha : a≤b)
    (hd : ∀ t∈Icc a b, D t≤C) : F b-F a≤C*(b-a) := by
  have ht (t : ℝ) := (((hasDerivAt_id' t).const_mul C).fun_sub (h t))
  have hm : MonotoneOn (fun t => C*t-F t) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t _ => (ht t).continuousAt.continuousWithinAt)
      (fun t _ => (ht t).differentiableAt.differentiableWithinAt)
    intro t ht'
    rw [(ht t).deriv,mul_one]
    exact sub_nonneg.mpr (hd t (interior_subset ht'))
  linarith only [hm ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩ ha]

theorem mixed_window {ι : Type*} {l : Ultrafilter ι} {v : ι → ℝ → Space}
    (hv : ∀ i, Solution f (v i)) (ht : ∀ t, Tendsto (fun i => v i t) l (𝓝 (x t)))
    (ho : IsOpen S) (hx : ∀ t∈Icc a b, x t∈S) :
    ∀ᶠ i in (l:Filter ι), ∀ t∈Icc a b, v i t∈S := by
  classical
  by_contra! hn
  have he : ∀ᶠ i in (l:Filter ι), ∃ t∈Icc a b, v i t∉S := hn
  let d (i : ι) := if h : ∃ t∈Icc a b, v i t∉S then h.choose else 0
  have hr : ∀ᶠ i in (l:Filter ι), d i∈Icc a b ∧ v i (d i)∉S :=
    he.mono fun i h => by simp only [d,dite_eq_left h];exact h.choose_spec
  obtain ⟨t,hm,hs⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map d) (hr.mono fun _ h => h.1)
  have hu := Solution.moving_time (Eventually.of_forall hv) tendsto_const_nhds
    (show Tendsto d l (𝓝 t) from hs) (ht t)
  obtain ⟨i,h,h'⟩ := (hr.and (hu.eventually (ho.mem_nhds (hx t hm)))).exists
  exact h.2 h'

theorem backwards_min {G D : Space → ℝ} (hz : Solution f z) (hc : ∀ t,z t∈S)
    (hG : ∀ v∈S, ContinuousAt G v) (hd : ∀ t, HasDerivAt (G ∘ z) (D (z t)) t)
    (hbound : ∀ t, D (z t)≤C)
    (hneg : ∀ x, Solution f x → (∀ t, x t∈closure S) → x 0∉S →
      ∃ (U : Set Space) (a d : ℝ), IsOpen U ∧ d<0 ∧ 0≤a ∧
        (∀ t, a≤t → x t∈U) ∧ (∀ v∈U, v∈S → D v≤d)) :
    ∃ m : ℝ, ∀ t≤0, m≤G (z t) := by
  by_contra! hh
  have hmin (B : ℝ) : ∃ t : ℝ, t≤0 ∧ G (z t)<B ∧ ∀ r∈Icc t 0, G (z t)≤G (z r) := by
    obtain ⟨s,hs,ht⟩ := hh B
    obtain ⟨t,hv,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs)
      (show ContinuousOn (fun t => G (z t)) (Icc s 0) from fun y _ => (hd y).continuousAt.continuousWithinAt)
    exact ⟨t,hv.2,(hm ⟨le_rfl,hs⟩).trans_lt ht,fun r hr => hm ⟨hv.1.trans hr.1,hr.2⟩⟩
  choose r hr hb hm using hmin
  let v (i t : ℝ) := z (t+r i)
  let l := Ultrafilter.of (atBot : Filter ℝ)
  have hlo : (l:Filter ℝ)≤atBot := Ultrafilter.of_le _
  have he (B : ℝ) : ∀ᶠ i in (l:Filter ℝ), G (z (r i))<B :=
    ((eventually_le_atBot B).filter_mono hlo).mono fun i hi => (hb i).trans_le hi
  have htail (T : ℝ) : ∀ᶠ i in (l:Filter ℝ), T+r i≤0 := by
    let M := |C|+1
    have hM : 0<M := by unfold M;positivity
    have hC : C≤M := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
    filter_upwards [he (G (z 0)-M*T)] with i hi
    have hu := interval_bound hd (hr i) (fun t _ => (hbound t).trans hC)
    change G (z 0)-G (z (r i))≤M*(0-r i) at hu
    by_contra! h₁
    linarith only [hu,hi,mul_pos hM h₁]
  have hv (i) : Solution f (v i) := hz.shift (r i)
  obtain ⟨x,hx,hxt⟩ := Solution.extract (l:=l) (Eventually.of_forall hv) tendsto_const_nhds
  have hs (t) : x t∈closure S := isClosed_closure.mem_of_tendsto (hxt t)
    (Eventually.of_forall fun _ => subset_closure (hc _))
  have hn : x 0∉S := by
    intro h
    have hG' := ((hG _ h).tendsto.comp (hxt 0)).eventually (lt_mem_nhds (sub_one_lt (G (x 0))))
    obtain ⟨i,h,h'⟩ := ((he (G (x 0)-1)).and hG').exists
    simp only [comp_apply,v,zero_add] at h'
    exact h.not_gt h'
  obtain ⟨U,a,d,ho,hneg,ha,hx',hu⟩ := hneg x hx hs hn
  let b := a+(|C*a|+1)/(-d)
  have hh : a<b := by unfold b;exact lt_add_of_pos_right _ (div_pos (by positivity) (neg_pos.mpr hneg))
  obtain ⟨i,hi,ht⟩ := ((htail b).and (mixed_window hv hxt ho
    (show ∀ t∈Icc a b, x t∈U from fun t h => hx' t h.1))).exists
  have h₁ := interval_bound hd (show r i≤a+r i by linarith) (fun t _ => hbound t)
  have h₂ : ∀ t∈Icc (a+r i) (b+r i), D (z t)≤d := by
    intro t hs
    have h := ht (t-r i) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simp only [v,sub_add_cancel] at h
    exact hu _ h (hc t)
  have h₃ := interval_bound hd (show a+r i≤b+r i by linarith) h₂
  have h₄ := hm i (b+r i) ⟨by linarith,hi⟩
  have hd' : d*(b-a)= -(|C*a|+1) := by
    have he := hneg.ne
    unfold b;field_simp;ring
  simp only [comp_apply] at h₁ h₃
  linarith only [hd',h₁,h₃,h₄,le_abs_self (C*a)]

end Chambers.Ascend
