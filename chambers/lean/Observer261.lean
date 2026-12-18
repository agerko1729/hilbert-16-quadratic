import Exposed261

/-! A one-sided rotation test with a second scalar observer.
A negative quadrant propagates forward, its reflection propagates
backward, and each contradicts the sign of the limiting observer. -/
open Filter Set
open scoped Topology
namespace Chambers.RadialSense

variable {u v : ℝ → ℝ}

private theorem advance {u : ℝ → ℝ} {t : ℝ} (hc : ContinuousAt u t)
    (h : u t ≤ 0) (hd : u t = 0 → deriv u t < 0) :
    ∀ᶠ s in 𝓝[>] t, u s ≤ 0 := by
  rcases h.lt_or_eq with h|h
  · exact ((hc.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds).mono
      fun _ h => h.le
  have hz := eventually_nhdsWithin_sign_eq_of_deriv_neg (hd h) h
  filter_upwards [eventually_mem_nhdsWithin,hz.filter_mono nhdsWithin_le_nhds] with x hx he
  rw [sign_neg (sub_neg.mpr (show t < x from hx)),sign_eq_neg_one_iff] at he
  exact he.le

private theorem forward (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hb : ∀ t, u t = 0 → 0 < deriv u t*v t)
    (hc : ∀ t, u t < 0 → v t = 0 → deriv v t < 0)
    (hz : Tendsto v atTop (𝓝 0))
    (he : ∀ᶠ t in atTop, u t < 0 → deriv v t < 0)
    {t : ℝ} (ht : u t ≤ 0) (ht' : v t ≤ 0) : False := by
  let S := {t | u t ≤ 0 ∧ v t ≤ 0}
  have hS : IsClosed S := (isClosed_le hu.continuous continuous_const).inter
    (isClosed_le hv.continuous continuous_const)
  have ha (x : ℝ) (hx : x ∈ S) : ∀ᶠ s in 𝓝[>] x, s ∈ S := by
    have hl (he : u x = 0) : deriv u x < 0 ∧ v x < 0 :=
      (mul_pos_iff.mp (hb x he)).resolve_left fun h => hx.2.not_gt h.2
    refine (advance (hu x).continuousAt hx.1 (fun h => (hl h).1)).and
      (advance (hv x).continuousAt hx.2 ?_)
    intro h
    exact hc x (hx.1.lt_of_ne (fun h' => (hl h').2.ne h)) h
  have stay (x : ℝ) (hx : t ≤ x) : x ∈ S := by
    have he := hS.inter (isClosed_Icc (a:=t) (b:=x))
    exact he.Icc_subset_of_forall_mem_nhdsWithin ⟨ht,ht'⟩ (fun y hy => ha y hy.1) ⟨hx,le_rfl⟩
  have strict (x : ℝ) (hx : t < x) : u x < 0 := by
    refine (stay x hx.le).1.lt_of_ne fun he => ?_
    have hm : IsLocalMax u x := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      rw [he]
      exact (stay _ hy.le).1
    have hi := hb x he
    rw [hm.deriv_eq_zero,zero_mul] at hi
    exact lt_irrefl _ hi
  obtain ⟨a,ha⟩ := eventually_atTop.mp (he.and (eventually_gt_atTop t))
  have hanti : StrictAntiOn v (Ici a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hv.continuous.continuousOn
    intro x hx
    obtain ⟨h,h'⟩ := ha _ (show x ∈ Ici a from interior_subset hx)
    exact h (strict _ h')
  have hi : v (a+1) < 0 :=
    (hanti (show a ≤ a from le_rfl) (show a ≤ a+1 by linarith) (by linarith)).trans_le
      (stay a (ha _ le_rfl).2.le).2
  have hlt : 0 ≤ v (a+1) := le_of_tendsto hz ((eventually_gt_atTop (a+1)).mono fun s hs =>
    (hanti (show a ≤ a+1 by linarith) (show a ≤ s by linarith) hs).le)
  exact hi.not_ge hlt

theorem always (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hb : ∀ t, u t = 0 → 0 < deriv u t*v t)
    (hc : ∀ t, u t < 0 → v t = 0 → deriv v t < 0)
    (hz : Tendsto v atTop (𝓝 0)) (hl : Tendsto v atBot (𝓝 0))
    (he : ∀ᶠ t in atTop, u t < 0 → deriv v t < 0)
    (hf : ∀ᶠ t in atBot, u t < 0 → deriv v t < 0) (t : ℝ) : 0 < u t := by
  by_contra! ht
  rcases le_total (v t) 0 with h|h
  · exact forward hu hv hb hc hz he ht h
  let U := fun s : ℝ => u (-s)
  let V := fun s : ℝ => -v (-s)
  have hU (s : ℝ) : HasDerivAt U (-deriv u (-s)) s :=
    ((hu (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).congr_deriv (by ring)
  have hV (s : ℝ) : HasDerivAt V (deriv v (-s)) s :=
    (((hv (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).neg).congr_deriv (by ring)
  have hh : ∀ᶠ s in atTop, U s < 0 → deriv V s < 0 := by
    filter_upwards [tendsto_neg_atTop_atBot.eventually hf] with s hs
    rw [(hV s).deriv]; exact hs
  refine forward (fun s => (hU s).differentiableAt) (fun s => (hV s).differentiableAt)
    ?_ ?_ ?_ hh (t:=-t) (by simpa [U] using ht) (by simp [V,h])
  · intro s hs
    rw [(hU s).deriv]
    simpa [V] using hb (-s) hs
  · intro s hs hs'
    rw [(hV s).deriv]
    exact hc (-s) hs (neg_eq_zero.mp hs')
  simpa [V,Function.comp_def] using (hl.comp tendsto_neg_atTop_atBot).neg

end Chambers.RadialSense