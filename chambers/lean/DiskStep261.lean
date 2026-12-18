import Solution261

/-!
# Existence of complete trajectories in the compactification

Picard–Lindelöf gives a uniform time step on the disk. Scalar
linear equations preserve the sphere and the sign of the last
coordinate. Uniqueness patches the open time intervals.
-/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Solution

variable {f : Coeff} {x y : ℝ → Space} {a b s t : ℝ}

private lemma factor {u c : ℝ → ℝ} (hc : ContinuousOn c (Ioo a b))
    (h : ∀ v ∈ Ioo a b, HasDerivAt u (c v*u v) v)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : ∃ r > 0, u t = r*u s := by
  let d := min s t
  let e := max s t
  have hd : d ≤ e := min_le_max
  have he : Icc d e ⊆ Ioo a b :=
    fun _ hx => ⟨(lt_min hs.1 ht.1).trans_le hx.1,hx.2.trans_lt (max_lt hs.2 ht.2)⟩
  let z : ℝ → ℝ := fun w => c (projIcc d e hd w)
  have hz : Continuous z :=
    ((hc.mono he).domRestrict).comp continuous_projIcc
  let Q := fun w => u w * Real.exp (-duration z w)
  have hQ (w : ℝ) (hw : w ∈ Icc d e) : HasDerivAt Q 0 w := by
    have heq : z w = c w := by simp [z,projIcc_of_mem hd hw]
    have h₀ := (h w (he hw)).mul ((duration_deriv hz w).neg.exp)
    rw [heq] at h₀
    exact h₀.congr_deriv (by simp; ring)
  have hsd : s ∈ Icc d e := ⟨min_le_left _ _,le_max_left _ _⟩
  have htd : t ∈ Icc d e := ⟨min_le_right _ _,le_max_right _ _⟩
  have heq : Q t = Q s := by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc d e)
      (fun x hx => (hQ x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hQ x (interior_subset hx)).hasDerivWithinAt)
      (fun _ _ => le_rfl)
    have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc d e)
      (fun x hx => (hQ x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hQ x (interior_subset hx)).hasDerivWithinAt)
      (fun _ _ => le_rfl)
    rcases le_total s t with h|h
    · exact le_antisymm (ha hsd htd h) (hm hsd htd h)
    · exact le_antisymm (hm htd hsd h) (ha htd hsd h)
  refine ⟨Real.exp (-duration z s) / Real.exp (-duration z t),by positivity,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (Real.exp_ne_zero _)]
  simpa [Q,mul_comm] using heq

def partialDisk (f : Coeff) (x : ℝ → Space) (s : Set ℝ) :=
  ∀ t ∈ s, HasDerivAt x (compact f (x t)) t ∧ x t ∈ disk

theorem disk_step (hx : ∀ t ∈ Ioo a b, HasDerivAt x (compact f (x t)) t)
    (hs : s ∈ Ioo a b) (hp : x s ∈ disk) : partialDisk f x (Ioo a b) := by
  let c := fun t => -radial f (x t)
  have hc : ContinuousOn c (Ioo a b) :=
    (show Continuous (fun p => -radial f p) by unfold radial hom; fun_prop).comp_continuousOn
      (fun t ht => (hx t ht).continuousAt.continuousWithinAt)
  let G := fun t => dot (x t) (x t)-1
  have h₁ (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun u => (x u).2) (c t * (x t).2) t := (hx t ht).snd
  have h₂ (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt G (2*c t*G t) t := by
    have X : HasDerivAt (fun v => (x v).1.1) (compact f (x t)).1.1 t := (hx t ht).fst.fst
    have Y : HasDerivAt (fun v => (x v).1.2) (compact f (x t)).1.2 t := (hx t ht).fst.snd
    have Z : HasDerivAt (fun v => (x v).2) (compact f (x t)).2 t := (hx t ht).snd
    have h := (((X.mul X).add (Y.mul Y)).add (Z.mul Z)).sub_const 1
    exact h.congr_deriv (by unfold c G dot compact radial; ring)
  have hG : G s = 0 := by
    unfold G dot
    nlinarith only [hp.1]
  intro t ht
  obtain ⟨u,hu,he⟩ := factor hc h₁ hs ht
  obtain ⟨v,_,hv⟩ := factor (continuousOn_const.mul hc) h₂ hs ht
  refine ⟨hx t ht,?_,?_⟩
  · rw [hG,mul_zero] at hv
    unfold G dot at hv
    nlinarith only [hv]
  · rw [he]; exact mul_nonneg hu.le hp.2

theorem uniform_step (f : Coeff) :
    ∃ ε > 0, ∀ p ∈ disk, ∃ x, x 0 = p ∧ partialDisk f x (Ioo (-ε) ε) := by
  have hd : ContDiff ℝ 1 (compact f) := by unfold compact radial hom; fun_prop
  have h : ∀ᶠ ε : ℝ in 𝓝 0, ∀ p ∈ disk, p ∈ disk → 0 < ε →
      ∃ x, x 0 = p ∧ partialDisk f x (Ioo (-ε) ε) := by
    apply disk_compact.eventually_forall_of_forall_eventually
    intro p hp
    obtain ⟨r,hr,e,he,hc⟩ :=
      (hd.contDiffAt (x:=p)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    filter_upwards [prod_mem_nhds (eventually_lt_nhds he) (Metric.closedBall_mem_nhds p hr)]
      with w hw
    intro hp' hpos
    have he' : w.1 < e := hw.1
    obtain ⟨x,hx,hu⟩ := hc w.2 hw.2
    refine ⟨x,hx,disk_step (s:=0) ?_ ⟨neg_neg_of_pos hpos,hpos⟩ ?_⟩
    · intro t ht; exact hu _ ⟨by linarith [hw.1,ht.1],by linarith [hw.1,ht.2]⟩
    · rw [hx]; exact hp'
  obtain ⟨e,he,h⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,he,fun p hp => h p hp hp he⟩

end Chambers.Solution
