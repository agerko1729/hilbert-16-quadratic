import Reach261
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Path germs under passive inequalities

We formalize the passage from a connected germ of coefficient vectors
to a connected germ with additional strict inequalities, used in §71.
The lift works also in the absence of an independent normal direction
for each inequality.
-/

open Function Set Filter
open scoped Topology

namespace Chambers

variable {X E P : Type*}

/-- Points of the selected side occur arbitrarily near the base and
can be joined arbitrarily near the base, upon shrinking the endpoints. -/
def PathGerm [TopologicalSpace X] (C : Set X) (x₀ : X) : Prop :=
  x₀ ∈ closure C ∧ ∀ W ∈ 𝓝 x₀, ∃ V ∈ 𝓝 x₀,
    ∀ p ∈ C ∩ V, ∀ q ∈ C ∩ V, JoinedIn (C ∩ W) p q

section Direction
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem local_increase {F : E → ℝ} {D : E →L[ℝ] ℝ} {x₀ v : E}
    (hd : HasStrictFDerivAt F D x₀) (hv : 0 < D v) :
    ∀ᶠ w : E × ℝ in 𝓝 (x₀, 0), 0 < w.2 → F w.1 < F (w.1 + w.2 • v) := by
  let c := D v / (‖v‖ + 1)
  have hn : 0 < ‖v‖ + 1 := by positivity
  have hc : 0 < c := div_pos hv hn
  have hbound : c * ‖v‖ < D v := calc
    c * ‖v‖ < c * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hc
    _ = D v := div_mul_cancel₀ _ hn.ne'
  let g := fun w : E × ℝ => (w.1 + w.2 • v, w.1)
  have hg : Continuous g := (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk
    continuous_fst
  have htend : Tendsto g (𝓝 (x₀,0)) (𝓝 (x₀,x₀)) := by
    simpa [g] using (hg.tendsto (x₀,0))
  filter_upwards [htend.eventually (hd.isLittleO.bound hc)] with w hw
  intro ht
  change ‖F (w.1 + w.2 • v) - F w.1 - D (w.1 + w.2 • v - w.1)‖ ≤
    c * ‖w.1 + w.2 • v - w.1‖ at hw
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos ht] at hw
  have h := (abs_le.mp hw).1
  have h' := mul_lt_mul_of_pos_left hbound ht
  linarith

theorem strict_continuous_near {F : E → ℝ} {D : E →L[ℝ] ℝ} {x₀ : E}
    (hd : HasStrictFDerivAt F D x₀) : ∀ᶠ x in 𝓝 x₀, ContinuousAt F x := by
  obtain ⟨K, S, hS, hK⟩ := hd.exists_lipschitzOnWith
  filter_upwards [eventually_mem_nhds_iff.mpr hS] with x hx
  exact hK.continuousOn.continuousAt hx

end Direction

section Push

variable [NormedAddCommGroup X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The regular side over the selected root locus with additional tests. -/
def restrictedSide (C : Set X) (S : Set (X × E)) : Set (X × E) :=
  {p | p.1 ∈ C ∧ p ∈ S}

/-- A passive displacement leaves the first (root) coordinates unchanged. -/
def push (v : E) (w : (X × E) × ℝ) : X × E :=
  (w.1.1, w.1.2 + w.2 • v)

theorem push_cont (v : E) : Continuous (push (X := X) v) := by
  unfold push
  fun_prop

theorem PathGerm.push {C : Set X} {a : X × E} (h : PathGerm C a.1)
    (S : Set (X × E)) (v : E)
    (hp : ∀ᶠ w : (X × E) × ℝ in 𝓝 (a,0),
      0 < w.2 → (w.1 = a ∨ w.1 ∈ S) → Chambers.push v w ∈ interior S) :
    PathGerm (restrictedSide C S) a := by
  let f := Chambers.push (X := X) v
  have hf : Continuous f := push_cont v
  have fzero : ∀ p : X × E, f (p, 0) = p := by intro p; simp [f,Chambers.push]
  -- Pick one small positive shift and constrain all shifts from zero up
  -- to this value to stay in the desired neighborhood.
  have key (W : Set (X × E)) (hw : W ∈ 𝓝 a) :
      (W ∩ restrictedSide C S).Nonempty ∧ ∃ V ∈ 𝓝 a,
      ∀ p ∈ restrictedSide C S ∩ V, ∀ q ∈ restrictedSide C S ∩ V,
        JoinedIn (restrictedSide C S ∩ W) p q := by
    have inW : ∀ᶠ w : (X × E) × ℝ in 𝓝 (a, 0), f w ∈ interior W := by
      apply (hf.tendsto (a,0)).eventually
      rw [fzero]
      exact interior_mem_nhds.mpr hw
    obtain ⟨N, hN, R, hR, hNR⟩ := mem_nhds_prod_iff.1 (inW.and hp)
    obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp hR
    let r : ℝ := δ / 2
    have hr : 0 < r := half_pos hd
    have hseg : Icc 0 r ⊆ R := by
      intro t ht
      apply hδ
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (half_lt_self hd)
    have ha : (a,r) ∈ N ×ˢ R := ⟨mem_of_mem_nhds hN, hseg ⟨hr.le, le_rfl⟩⟩
    have htarget : S ∩ W ∈ 𝓝 (f (a,r)) := inter_mem
      (mem_interior_iff_mem_nhds.1 ((hNR ha).2 hr (Or.inl rfl)))
      (mem_interior_iff_mem_nhds.1 (hNR ha).1)
    -- A product tube around the endpoint is available for moving the
    -- first coordinate along C and the shifted second coordinate freely.
    obtain ⟨B, hB, D, hD, hin⟩ := mem_nhds_prod_iff.1 htarget
    obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp hD
    let Q := Metric.ball (a.2 + r • v) ε
    obtain ⟨H, hH, hpath⟩ := h.2 B hB
    obtain ⟨u, hu, huC⟩ := mem_closure_iff_nhds.1 h.1 B hB
    have hz : (u,a.2 + r • v) ∈ S ∩ W := hin ⟨hu, mem_of_mem_nhds hD⟩
    refine ⟨⟨(u,a.2 + r • v), hz.2, huC, hz.1⟩, ?_⟩
    let V := N ∩ (fun p => f (p, r)) ⁻¹' (H ×ˢ Q)
    have hV : V ∈ 𝓝 a := by
      have hrcont : Continuous (fun p => f (p,r)) :=
        hf.comp (continuous_id.prodMk continuous_const)
      apply inter_mem hN
      exact (hrcont.tendsto a) (prod_mem_nhds hH (Metric.ball_mem_nhds _ he))
    let T := restrictedSide C S ∩ W
    have advance (p : X × E) (h₁ : p ∈ restrictedSide C S ∩ V) :
        JoinedIn T p (f (p,r)) := by
      have along (t : ℝ) (ht : t ∈ Icc 0 r) : f (p,t) ∈ T := by
        have hpt : (p,t) ∈ N ×ˢ R := ⟨h₁.2.1, hseg ht⟩
        have hs : f (p,t) ∈ S := by
          rcases eq_or_lt_of_le ht.1 with h0 | htpos
          · rw [← h0, fzero]
            exact h₁.1.2
          · exact interior_subset ((hNR hpt).2 htpos (Or.inr h₁.1.2))
        exact ⟨⟨h₁.1.1, hs⟩, interior_subset (hNR hpt).1⟩
      let g := fun t : ℝ => f (p,t * r)
      have hg : Continuous g := hf.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const))
      apply JoinedIn.ofLine hg.continuousOn
        (by simp only [g, zero_mul, fzero]) (by simp only [g, one_mul])
      rintro _ ⟨t, ht, rfl⟩
      exact along (t*r) ⟨mul_nonneg ht.1 hr.le, mul_le_of_le_one_left hr.le ht.2⟩
    refine ⟨V, hV, ?_⟩
    intro p h₁ q h₂
    have hu' : JoinedIn (C ∩ B) p.1 q.1 :=
      hpath _ ⟨h₁.1.1,h₁.2.2.1⟩ _ ⟨h₂.1.1,h₂.2.2.1⟩
    have hqpath : IsPathConnected Q := (convex_ball _ _).isPathConnected
      ⟨_, Metric.mem_ball_self he⟩
    have hz' : JoinedIn Q (p.2 + r • v) (q.2 + r • v) :=
      hqpath.joinedIn _ h₁.2.2.2 _ h₂.2.2.2
    have hsub : (C ∩ B) ×ˢ Q ⊆ T := by
      intro w hw'
      have htest : w ∈ S ∩ W := hin ⟨hw'.1.2, hε hw'.2⟩
      exact ⟨⟨hw'.1.1, htest.1⟩, htest.2⟩
    have hm : JoinedIn T (f (p,r)) (f (q,r)) := (hu'.prod hz').mono hsub
    exact (advance p h₁).trans (hm.trans (advance q h₂).symm)
  exact ⟨mem_closure_iff_nhds.2 (fun W hW => (key W hW).1), fun W hW => (key W hW).2⟩

end Push

section Passive
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type*} [Finite I]

/-- Common-direction test with strict derivatives. Inactive inequalities
only have to stay strict. All active inequalities can be redundant. -/
theorem PathGerm.strict_passive {C : Set X} {a : X × E} (h : PathGerm C a.1)
    (F : I → X × E → ℝ) (D : I → (X × E) →L[ℝ] ℝ)
    (hd : ∀ i, HasStrictFDerivAt (F i) (D i) a) (hn : ∀ i, 0 ≤ F i a)
    (v : E) (hv : ∀ i, F i a = 0 → 0 < D i (0,v)) :
    PathGerm {p | p.1 ∈ C ∧ ∀ i, 0 < F i p} a := by
  let S := {p | ∀ i, 0 < F i p}
  let f := Chambers.push (X := X) v
  have heq (w : (X × E) × ℝ) : f w = w.1 + w.2 • (0,v) := by
    apply Prod.ext
    · simp [f, Chambers.push]
    · rfl
  have hf : Tendsto f (𝓝 (a,0)) (𝓝 a) := by
    have ht := (push_cont (X := X) v).tendsto (a,0)
    change Tendsto f _ (𝓝 (f (a,0))) at ht
    simpa only [heq, zero_smul, add_zero] using ht
  have ctr : ∀ᶠ w in 𝓝 (a,0), ∀ i, ContinuousAt (F i) (f w) :=
    eventually_all.mpr (fun i => hf.eventually (strict_continuous_near (hd i)))
  have pos : ∀ᶠ w : (X × E) × ℝ in 𝓝 (a,0), ∀ i,
      0 < w.2 → (w.1 = a ∨ w.1 ∈ S) → 0 < F i (f w) := by
    apply eventually_all.mpr
    intro i
    by_cases h0 : F i a = 0
    · filter_upwards [local_increase (hd i) (hv i h0)] with w hinc ht hstart
      have lower : 0 ≤ F i w.1 := hstart.elim (fun he => he.symm ▸ hn i)
        (fun hp => (hp i).le)
      rw [heq]
      exact lower.trans_lt (hinc ht)
    · have hi : 0 < F i a := lt_of_le_of_ne (hn i) (Ne.symm h0)
      filter_upwards [hf.eventually ((hd i).continuousAt (Ioi_mem_nhds hi))]
        with w hw _ _
      exact hw
  apply h.push S v
  filter_upwards [ctr, pos] with w hc hb ht ha
  apply mem_interior_iff_mem_nhds.2
  exact eventually_all.mpr (fun i => hc i (Ioi_mem_nhds (hb i ht ha)))

/-- §15 common-direction lemma. The root coordinates have no
differentiability or manifold hypotheses. -/
theorem PathGerm.passive {C : Set X} {a : X × E} (h : PathGerm C a.1)
    (F : I → X × E → ℝ) (hd : ∀ i, ContDiffAt ℝ 1 (F i) a) (hn : ∀ i, 0 ≤ F i a)
    (v : E) (hv : ∀ i, F i a = 0 → 0 < fderiv ℝ (F i) a (0,v)) :
    PathGerm {p | p.1 ∈ C ∧ ∀ i, 0 < F i p} a :=
  h.strict_passive F (fun i => fderiv ℝ (F i) a)
    (fun i => (hd i).hasStrictFDerivAt one_ne_zero) hn v hv

end Passive


section CountFromLimits

variable [TopologicalSpace X] {S U : Set X} {x₀ : X}

/-- Near the wall point, all members of the selected regular side
belong to the same chamber. This does not put the wall point inside U. -/
def Selects (S U : Set X) (p : X) (c : ConnectedComponents U) : Prop :=
  ∀ᶠ x in 𝓝 p, x ∈ S → ∀ hx : x ∈ U, ConnectedComponents.mk (⟨x,hx⟩ : U) = c

theorem PathGerm.selects (h : PathGerm S x₀) (hs : S ⊆ U) :
    ∃ c : ConnectedComponents U, Selects S U x₀ c := by
  obtain ⟨V, hV, hj⟩ := h.2 univ univ_mem
  obtain ⟨x, hx, hxs⟩ := mem_closure_iff_nhds.1 h.1 V hV
  refine ⟨ConnectedComponents.mk (⟨x,hs hxs⟩ : U), ?_⟩
  filter_upwards [hV] with y hy hys hyu
  have hjoin : JoinedIn U y x :=
    (hj _ ⟨hys,hy⟩ _ ⟨hxs,hx⟩).mono (inter_subset_left.trans hs)
  exact mk_eq_of_joined hjoin.joined_subtype

theorem Selects.unique {c d : ConnectedComponents U} (hc : Selects S U x₀ c)
    (hd : Selects S U x₀ d) (hs : S ⊆ U) (hp : x₀ ∈ closure S) : c = d := by
  obtain ⟨y, ⟨hy, hz⟩, hys⟩ := mem_closure_iff_nhds.1 hp _ (inter_mem hc hd)
  exact (hy hys (hs hys)).symm.trans (hz hys (hs hys))

theorem Selects.near {c : ConnectedComponents U} (hc : Selects S U x₀ c) :
    ∀ᶠ p in 𝓝 x₀, Selects S U p c :=
  eventually_eventually_nhds.mpr hc

/-- If a single subset of U describes the selected side along the
whole wall W, local compatibility follows from the path germs.
No further overlap or uniform width assumption is required. -/
theorem wall_selection {W : Set X} (hW : IsPreconnected W) (hS : S ⊆ U)
    (hg : ∀ p ∈ W, PathGerm S p) {p q : X} (hp : p ∈ W) (hq : q ∈ W)
    {c d : ConnectedComponents U} (hc : Selects S U p c) (hd : Selects S U q d) :
    c = d := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hW
  choose val hv using fun y : W => (hg y y.property).selects hS
  have constant : IsLocallyConstant val := by
    apply (IsLocallyConstant.iff_eventually_eq val).2
    intro y
    filter_upwards [(continuous_subtype_val.tendsto y).eventually (hv y).near] with z hz
    exact (hv z).unique hz hS (hg z z.property).1
  exact (hc.unique (hv ⟨p,hp⟩) hS (hg _ hp).1).trans
    ((constant.apply_eq_of_preconnectedSpace ⟨p,hp⟩ ⟨q,hq⟩).trans
      ((hv ⟨q,hq⟩).unique hd hS (hg _ hq).1))

/-- Reach the given limiting field on the specified side, e.g. the
side prescribing exactly the required number of simple positive roots.
Approach from arbitrary sides would give a false counting principle. -/
def Access (U S : Set X) (x p : X) : Prop :=
  p ∈ closure {y | y ∈ S ∧ JoinedIn U x y}

theorem Access.selects {x : U} (ha : Access U S x x₀)
    (hs : S ⊆ U) (hg : PathGerm S x₀) :
    Selects S U x₀ (ConnectedComponents.mk x) := by
  obtain ⟨c,hc⟩ := hg.selects hs
  obtain ⟨y, hy, hyS, hxy⟩ := mem_closure_iff_nhds.1 ha _ hc
  have he : ConnectedComponents.mk x = c :=
    (mk_eq_of_joined hxy.joined_subtype).trans (hy hyS (hs hyS))
  rw [he]
  exact hc

/-- Count by weak limits. The hypotheses allow an empty wall and
allow the *same* wall under several indices with different sides.
Density simplifies the initial choices but does not replace the
germ test at any point of the chosen walls. -/
theorem upper_from_limits {I : Type*} [LocallyConnectedSpace U]
    (W S : I → Set X) (hW : ∀ i, IsPreconnected (W i)) (hS : ∀ i, S i ⊆ U)
    (hg : ∀ i, ∀ p ∈ W i, PathGerm (S i) p)
    {D : Set U} (hD : Dense D)
    (access : ∀ x ∈ D, ∃ i, ∃ p ∈ W i, Access U (S i) x p) :
    Nonempty (ConnectedComponents U ↪ I) := by
  have visits : ∀ c : ConnectedComponents U, ∃ i, ∃ p ∈ W i, Selects (S i) U p c := by
    intro c
    obtain ⟨x,hx,rfl⟩ := dense_hits hD c
    obtain ⟨i,p,hp,hxp⟩ := access x hx
    exact ⟨i,p,hp,hxp.selects (hS i) (hg _ _ hp)⟩
  choose f p hp hc using visits
  refine ⟨⟨f,?_⟩⟩
  intro a b he
  have hb := hp b
  have hd := hc b
  rw [← he] at hb hd
  exact wall_selection (hW _) (hS _) (hg _) (hp a) hb (hc a) hd

end CountFromLimits

end Chambers
