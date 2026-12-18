import Problem261
import Reach261
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Constant changes of clock, including reversal of time. -/

open Set Function Filter
open scoped Topology
noncomputable section

namespace Chambers

theorem diff_compact_all (f : Coeff) : Differentiable ℝ (compact f) := by
  unfold compact radial hom
  simp only [pow_two]
  fun_prop

theorem smul_hom (c : ℝ) (f : Coeff) (p : Plane) (w : ℝ) :
    hom (c • f) p w = c • hom f p w := by
  apply Prod.ext <;> simp [hom] <;> ring

theorem smul_ang (c : ℝ) (f : Coeff) (p : Plane) : ang (c • f) p = c * ang f p := by
  simp [ang,smul_hom]
  ring

theorem smul_turn (c : ℝ) (f : Coeff) (p : Plane) : turn (c • f) p = c * turn f p := by
  simp [turn]
  ring

theorem smul_radial (c : ℝ) (f : Coeff) (z : Space) : radial (c • f) z = c * radial f z := by
  simp [radial,smul_hom]
  ring

theorem smul_tr (c : ℝ) (f : Coeff) (p : Plane) : tr (c • f) p = c * tr f p := by
  simp [tr]
  ring

theorem smul_det (c : ℝ) (f : Coeff) (p : Plane) : det (c • f) p = c^2 * det f p := by
  simp [det]
  ring

theorem smul_compact (c : ℝ) (f : Coeff) (z : Space) :
    compact (c • f) z = c • compact f z := by
  ext <;> simp [compact,smul_hom,smul_radial] <;> ring

theorem smul_fderiv (c : ℝ) (f : Coeff) (z v : Space) :
    fderiv ℝ (compact (c • f)) z v = c • fderiv ℝ (compact f) z v := by
  have he : compact (c • f) = c • compact f := funext (smul_compact c f)
  rw [he, ((diff_compact_all f z).hasFDerivAt.const_smul c).fderiv]
  rfl

variable {f g : Coeff} {c : ℝ}

theorem scale_badFinite (hc : c ≠ 0) : badFinite f → badFinite (c • f) := by
  rintro ⟨p,hv,hd⟩
  refine ⟨p,?_,?_⟩
  · show hom (c • f) p 1 = 0
    rw [smul_hom, show hom f p 1 = 0 from hv, smul_zero]
  rw [smul_det,smul_tr]
  rcases hd with hd | ⟨hd,ht⟩
  · exact Or.inl (by rw [hd,mul_zero])
  · exact Or.inr ⟨mul_pos (sq_pos_of_ne_zero hc) hd, by rw [ht, mul_zero]⟩

theorem scale_badInfinity (c : ℝ) : badInfinity f → badInfinity (c • f) := by
  rintro ⟨p,hp,ha,hd⟩
  refine ⟨p,hp,by rw [smul_ang,ha,mul_zero],?_⟩
  rcases hd with h | h
  · exact Or.inl (by rw [smul_hom,h,smul_zero])
  · exact Or.inr (by rw [smul_turn,h,mul_zero])

theorem scale_saddle (hc : c ≠ 0) {a : Space} : saddle f a → saddle (c • f) a := by
  rintro ⟨ha,he,h⟩
  refine ⟨ha, by rw [smul_compact,he,smul_zero], ?_⟩
  rcases h with ⟨hw,h⟩ | ⟨hw,h⟩
  · left
    exact ⟨hw, by rw [smul_det]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) h⟩
  · right
    refine ⟨hw,?_⟩
    rw [smul_turn,smul_radial]
    have ht := mul_pos (sq_pos_of_ne_zero hc) h
    linarith

variable {z v : ℝ → Space} {T : ℝ}

theorem Trajectory.clock {θ : ℝ → ℝ} (h : Trajectory f z) (hc : c ≠ 0)
    (hθ : ∀ t, HasDerivAt θ c t) : Trajectory (c • f) (z ∘ θ) where
  mem t := h.mem (θ t)
  ode t := by rw [smul_compact]; exact (h.ode (θ t)).scomp t (hθ t)
  moving t := by
    rw [smul_compact]
    exact smul_ne_zero hc (h.moving _)

theorem linearized_clock {θ : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ c t)
    (h : ∀ t, HasDerivAt v (fderiv ℝ (compact f) (z t) (v t)) t) :
    ∀ t, HasDerivAt (v ∘ θ) (fderiv ℝ (compact (c • f)) (z (θ t)) (v (θ t))) t := by
  intro t
  rw [smul_fderiv]
  exact (h (θ t)).scomp t (hθ t)

theorem positive_clock (c t : ℝ) : HasDerivAt (fun s => c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

theorem ClosedOrbit.scale (h : ClosedOrbit f z T) (hc : 0 < c) :
    ClosedOrbit (c • f) (z ∘ fun t => c*t) (T/c) := by
  have ht : c * (T/c) = T := mul_div_cancel₀ T hc.ne'
  refine ⟨h.toTrajectory.clock hc.ne' (positive_clock c), div_pos h.pos hc, ?_, ?_⟩
  · intro t
    simp only [Function.comp_apply, mul_add, ht]
    exact h.periodic _
  · have hm : MapsTo (fun t => c * t) (Ico 0 (T/c)) (Ico 0 T) := by
      intro t h₀
      exact ⟨mul_nonneg hc.le h₀.1, ht ▸ mul_lt_mul_of_pos_left h₀.2 hc⟩
    intro s hs t ht' hst
    exact mul_left_cancel₀ hc.ne' (h.simple (hm hs) (hm ht') hst)

theorem scale_neutral (hc : 0 < c) : neutral f → neutral (c • f) := by
  rintro ⟨z,T,hz,v,hv,hd,hi,b,hb⟩
  refine ⟨z ∘ fun t => c*t,T/c,hz.scale hc,v ∘ fun t => c*t,
    linearized_clock (positive_clock c) hv,fun t => hd _,?_,?_⟩
  · intro r
    simpa only [Function.comp_apply, mul_zero, smul_compact, smul_smul] using hi (r*c)
  · refine ⟨b/c,?_⟩
    simpa only [Function.comp_apply, mul_zero, mul_div_cancel₀ T hc.ne',
      smul_compact, smul_smul, div_mul_cancel₀ b hc.ne'] using hb

theorem scale_edge (hc : 0 < c) {a b : Space} : edge f a b → edge (c • f) a b := by
  rintro ⟨ha,hb,z,hz,hza,hzb⟩
  refine ⟨scale_saddle hc.ne' ha, scale_saddle hc.ne' hb, _, hz.clock hc.ne' (positive_clock c),
    hza.comp ?_, hzb.comp ?_⟩
  · exact tendsto_id.const_mul_atBot hc
  · exact tendsto_id.const_mul_atTop hc

theorem scale_circuit (hc : 0 < c) : circuit f → circuit (c • f) := by
  rintro ⟨a,ha⟩
  exact ⟨a, Relation.TransGen.mono (fun _ _ h => scale_edge hc h) _ _ ha⟩

theorem reversing_clock (T t : ℝ) : HasDerivAt (fun s => T-s) (-1) t := by
  exact HasDerivAt.const_sub T (hasDerivAt_id' t)

theorem ClosedOrbit.simple_Ioc (h : ClosedOrbit f z T) : InjOn z (Ioc 0 T) := by
  have hp : z T = z 0 := by simpa using h.periodic 0
  have end_unique (r : ℝ) (hr : r ∈ Ioc 0 T) (he : z r = z T) : r = T := by
    rcases lt_or_eq_of_le hr.2 with hl | heq
    · have hh := h.simple ⟨hr.1.le,hl⟩ ⟨le_refl _, h.pos⟩ (he.trans hp)
      exact (hr.1.ne' hh).elim
    · exact heq
  intro s hs t ht he
  rcases lt_or_eq_of_le hs.2 with hs' | hs'
  · rcases lt_or_eq_of_le ht.2 with ht' | ht'
    · exact h.simple ⟨hs.1.le,hs'⟩ ⟨ht.1.le,ht'⟩ he
    · rw [ht'] at he ⊢
      exact end_unique _ hs he
  · rw [hs'] at he ⊢
    exact (end_unique _ ht he.symm).symm

theorem ClosedOrbit.reverse (h : ClosedOrbit f z T) :
    ClosedOrbit ((-1:ℝ) • f) (z ∘ fun t => T-t) T := by
  refine ⟨h.toTrajectory.clock (by norm_num) (reversing_clock T), h.pos, ?_, ?_⟩
  · intro t
    change z (T-(t+T)) = z (T-t)
    have h₁ := h.periodic (T-(t+T))
    rw [show T-(t+T)+T = T-t by ring] at h₁
    exact h₁.symm
  · have hm : MapsTo (fun t => T-t) (Ico 0 T) (Ioc 0 T) := by
      intro u hu
      exact ⟨sub_pos.mpr hu.2, sub_le_self _ hu.1⟩
    intro s hs t ht he
    have hst : T-s = T-t := h.simple_Ioc (hm hs) (hm ht) he
    linarith

/-- The transported variation need not be periodic. Reversing it about
T (rather than zero) uses precisely the given shear relation at T. -/
theorem reverse_neutral : neutral f → neutral ((-1:ℝ) • f) := by
  rintro ⟨z,T,hz,v,hv,hd,hi,b,hb⟩
  have hp : z T = z 0 := by simpa using hz.periodic 0
  refine ⟨z ∘ fun t => T-t,T,hz.reverse,v ∘ fun t => T-t,
    linearized_clock (reversing_clock T) hv,fun t => hd _,?_,?_⟩
  · intro r h
    simp only [Function.comp_apply, sub_zero, hp, smul_compact, smul_smul] at h
    apply hi (r*(-1)-b)
    rw [sub_smul,← h,hb]
    abel
  · refine ⟨b,?_⟩
    simp only [Function.comp_apply,sub_self, sub_zero,hp,smul_compact, smul_smul,
      mul_neg_one,hb]
    rw [neg_smul]
    abel

theorem reverse_edge {a b : Space} : edge f a b → edge ((-1:ℝ) • f) b a := by
  rintro ⟨ha,hb,z,hz,hza,hzb⟩
  have hn : (-1:ℝ) ≠ 0 := by norm_num
  have ht (t : ℝ) : HasDerivAt (fun s : ℝ => -s) (-1) t := by
    simpa only [zero_sub] using reversing_clock 0 t
  exact ⟨scale_saddle hn hb, scale_saddle hn ha, _, hz.clock hn ht,
    hzb.comp tendsto_neg_atBot_atTop,hza.comp tendsto_neg_atTop_atBot⟩

theorem reverse_chain {a b : Space} (h : Relation.TransGen (edge f) a b) :
    Relation.TransGen (edge ((-1:ℝ) • f)) b a := by
  induction h with
  | single h => exact .single (reverse_edge h)
  | tail h t ih => exact ih.head (reverse_edge t)

theorem reverse_circuit : circuit f → circuit ((-1:ℝ) • f) := by
  rintro ⟨a,ha⟩
  exact ⟨a,reverse_chain ha⟩

theorem scale_events (hc : c ≠ 0) : MapsTo (fun f : Coeff => c • f) events events := by
  have forward {r : ℝ} (hr : 0 < r) : MapsTo (fun f : Coeff => r • f) events events := by
    intro x h
    rcases h with h | h | h | h
    · exact Or.inl (scale_badFinite hr.ne' h)
    · exact Or.inr (Or.inl (scale_badInfinity _ h))
    · exact Or.inr (Or.inr (Or.inl (scale_neutral hr h)))
    · exact Or.inr (Or.inr (Or.inr (scale_circuit hr h)))
  have backward : MapsTo (fun f : Coeff => (-1:ℝ) • f) events events := by
    intro x h
    rcases h with h | h | h | h
    · exact Or.inl (scale_badFinite (by norm_num) h)
    · exact Or.inr (Or.inl (scale_badInfinity _ h))
    · exact Or.inr (Or.inr (Or.inl (reverse_neutral h)))
    · exact Or.inr (Or.inr (Or.inr (reverse_circuit h)))
  rcases lt_or_gt_of_ne hc with hh | hh
  · intro x hx
    simpa only [smul_smul, mul_neg_one, neg_neg] using forward (neg_pos.mpr hh) (backward hx)
  · exact forward hh

/-- Preservation of the excluded events extends automatically to
the closed discriminant under a continuous change of parameters. -/
theorem maps_discriminant {F : Coeff → Coeff} (hF : Continuous F)
    (he : MapsTo F events events) : MapsTo F discriminant discriminant :=
  closure_minimal (fun _ hx => subset_closure (he hx)) (isClosed_closure.preimage hF)

theorem scale_discriminant (hc : c ≠ 0) (f : Coeff) :
    c • f ∈ discriminant ↔ f ∈ discriminant := by
  have all {r : ℝ} (hr : r ≠ 0) : MapsTo (fun f : Coeff => r • f) discriminant discriminant :=
    maps_discriminant (by fun_prop) (scale_events hr)
  constructor
  · intro h
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using all (inv_ne_zero hc) h
  · intro h
    exact all hc h

theorem scale_U (hc : c ≠ 0) (f : Coeff) : c • f ∈ U ↔ f ∈ U :=
  not_congr (scale_discriminant hc f)

theorem neg_U (f : Coeff) : -f ∈ U ↔ f ∈ U := by
  simpa only [neg_one_smul] using scale_U (show (-1 : ℝ) ≠ 0 by norm_num) f

theorem joined_scale {f : Coeff} (hf : f ∈ U) (hc : 0 < c) : JoinedIn U f (c • f) := by
  let g : ℝ → Coeff := fun t => (1-t + t*c) • f
  have hg : Continuous g := by unfold g; fun_prop
  apply JoinedIn.ofLine hg.continuousOn (by simp [g]) (by simp [g])
  rintro _ ⟨t, ht, rfl⟩
  have hp : 0 < 1-t + t*c := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hc)
  exact (scale_U hp.ne' f).2 hf

end Chambers
