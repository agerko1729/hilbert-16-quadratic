import CircularRate261

/-! Hyperbolicity and absence of other periodic orbits and saddle
circuits in the two circular examples. -/
open Set Filter Function Chambers.Return
open scoped Topology
noncomputable section
namespace Chambers.Circles
variable {s : ℝ} {p a b : Space} {z : ℝ → Space} {T : ℝ}

theorem B_deriv (hz : Trajectory (sys s) z) (t : ℝ) (hg : G (z t) = 0) :
    HasDerivAt (B s ∘ z) ((8*s*(z t).1.1-4*(z t).1.2)*B s (z t)) t := by
  have h := (H_deriv hz t).add ((hz.X t).const_mul 4)
  convert h using 1 <;> try rfl
  rw [compact,formula,radial_eq,hg]
  unfold B
  ring

theorem nonneutral (hs : signs s) : ¬ neutral (sys s) := by
  intro he
  obtain ⟨z,T,hz,he⟩ := of_neutral he
  let q := fun t => growth (sys s) z t / B s (z t)
  have hG (t) := on_circle hz hs t
  have hB (t) := B_pos hs (hz.interior t) (hG t)
  have hr : Scalar s z q := by
    intro t
    have hd := (growth_deriv hz.toTrajectory t).div
      (B_deriv hz.toTrajectory t (hG t)) (hB t).ne'
    convert hd using 1 <;> try rfl
    simp only [q,rate,comp_apply,trace_eq,radial_eq,hG]
    field_simp
    ring
  have h : z T = z 0 := by simpa using hz.periodic 0
  have hq : q T = q 0 := by simp only [q,he,h,growth_zero]
  exact (div_pos (growth_pos _ _ _) (hB 0)).ne' (hr.no_return hz hs hq)

theorem only_orbit (hs : signs s) {L : Set Plane} (hL : (field (sys s)).PeriodicOrbit L) :
    L = loop := by
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hL
  obtain ⟨p,hp,hp'⟩ := he.subset (mem_range_self 0)
  have hG := on_circle hz hs 0
  have hW := (hz.interior 0).ne'
  apply hL.eq_of_mem (periodic hs) hp
  rw [unit_iff,←Lift.affine_up p,hp']
  unfold affine G at *
  dsimp only
  field_simp
  linarith

theorem cycles_eq (hs : signs s) : (field (sys s)).cycles = {loop} := by
  apply Subset.antisymm
  · exact fun _ h => only_orbit hs h.1
  · exact singleton_subset_iff.mpr (Return.orbit_isolated (nonneutral hs) (periodic hs))

theorem not_on (hs : signs s) (hp : saddle (sys s) p) : G p ≠ 0 := by
  obtain ⟨⟨hd,hw⟩,he,_⟩ := hp
  intro hg
  have hw' : 0 < p.2 := by unfold G at hg; nlinarith only [hd,hg,hw]
  have hb := B_pos hs hw' hg
  have h := (finite_zero hw'.ne' he).1
  rw [formula,hg] at h
  have h₁ : p.1.1 = 0 := (mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left hb.ne'
  have h₂ : B s p*p.1.2 = 0 := by simpa using congrArg Prod.fst h
  have h₂' := (mul_eq_zero.1 h₂).resolve_left hb.ne'
  simp [G,h₁,h₂',hw'.ne'] at hg

theorem plus_saddle (hp : saddle (sys 1) p) : p.2 = 0 := by
  rcases hp.2.2 with ⟨hw,hd⟩ | ⟨hw,_⟩
  · rcases classify_zero (Or.inl rfl) (finite_zero hw.ne' hp.2.1).2 with h|h <;>
      rw [h] at hd <;> norm_num [sys,det,focus,other] at hd
  · exact hw

theorem minus_saddle (hp : saddle (sys (-1)) p) : p = Lift.up (other (-1)) := by
  rcases hp.2.2 with ⟨hw,hd⟩ | ⟨hw,hd⟩
  · rcases classify_zero (Or.inr rfl) (finite_zero hw.ne' hp.2.1).2 with h|h
    · rw [h] at hd; norm_num [sys,det,focus] at hd
    · rw [←h,Lift.up_affine hp.1 hw]
  · have hu : p.1.1^2 + p.1.2^2 = 1 := by simpa [hw] using hp.1.1
    have he : (p.1,(0:ℝ)) = p := Prod.ext rfl hw.symm
    have hv := (boundary_zero hu (he.symm ▸ hp.2.1)).2
    have ha : ang (sys (-1)) p.1 = 4*p.1.1 - 12*p.1.2 := by
      simp [ang,hom,sys]
      linear_combination (4*p.1.1 - 12*p.1.2)*hu
    have ht : turn (sys (-1)) p.1 = -12*p.1.1 - 4*p.1.2 := by
      simp [turn,sys]
      linear_combination (-12*p.1.1 - 4*p.1.2)*hu
    have hr : radial (sys (-1)) p = 4*p.1.1 := by simp [radial_eq,G,hw,hu]
    rw [ha] at hv
    rw [ht,hr,show p.1.1 = 3*p.1.2 by linarith] at hd
    nlinarith only [hd,sq_nonneg p.1.2]

theorem level (hs : signs s) (hp : saddle (sys s) p) :
    ContinuousAt (fun z => test s z (G z)) p ∧
      test s p (G p) = if s = 1 then 0 else test s (Lift.up (other s)) (G (Lift.up (other s))) := by
  have hg := not_on hs hp
  rcases hs with rfl|rfl
  · have hw := plus_saddle hp
    simp only [test,ite_true,hw,mul_zero,zero_div,and_true]
    have cG : Continuous G := by unfold G; fun_prop
    have cH : Continuous (H 1) := by unfold H; fun_prop
    exact (cH.mul continuous_snd).continuousAt.div cG.continuousAt hg
  · have he := minus_saddle hp
    have hw : p.2 ≠ 0 := by rw [he,Lift.height]; exact inv_ne_zero (Lift.speed_pos _).ne'
    simp only [test,ite_eq_right (show (-1:ℝ) ≠ 1 by norm_num)]
    constructor
    · have cG : Continuous G := by unfold G; fun_prop
      have cH : Continuous (H (-1)) := by unfold H; fun_prop
      exact (cH.mul cG).neg.continuousAt.div (continuous_snd.pow 3).continuousAt (pow_ne_zero _ hw)
    · rw [he]

theorem edge_increase (hs : signs s) (h : edge (sys s) a b) :
    primitive (sys s) a < primitive (sys s) b := by
  obtain ⟨ha,hb,z,hz,h₀,h₁⟩ := h
  by_cases hw : ∀ t, (z t).2 = 0
  · exact ends_lt (hz.boundary_increase hw)
      (((continuous_primitive _).tendsto a).comp h₀)
      (((continuous_primitive _).tendsto b).comp h₁)
  push Not at hw
  obtain ⟨t,ht⟩ := hw
  have hi := hz.height_pos (lt_of_le_of_ne' (hz.mem t).2 ht)
  have hG := geom hz
  have hn : (G ∘ z) 0 ≠ 0 := by
    intro he
    have hv : G ∘ z = fun _ => 0 := by
      funext t
      rw [hG.constant hz t,he,zero_mul]
    have hc : Continuous G := by unfold G; fun_prop
    have hg := (hc.tendsto a).comp h₀
    rw [hv] at hg
    exact not_on hs ha (tendsto_nhds_unique hg tendsto_const_nhds)
  have hm := hG.increase hz hs hn hi
  obtain ⟨ca,ea⟩ := level hs ha
  obtain ⟨cb,eb⟩ := level hs hb
  have hh := ends_lt hm ((ca.tendsto.comp h₀).const_mul ((G ∘ z) 0))
    ((cb.tendsto.comp h₁).const_mul ((G ∘ z) 0))
  rw [ea,eb] at hh
  exact (lt_irrefl _ hh).elim

theorem nocircuit (hs : signs s) : ¬ circuit (sys s) := by
  rintro ⟨a,ha⟩
  have aux (x y : Space) (he : Relation.TransGen (edge (sys s)) x y) :
      primitive (sys s) x < primitive (sys s) y := by
    induction he with
    | single h => exact edge_increase hs h
    | tail _ h ih => exact ih.trans (edge_increase hs h)
  exact lt_irrefl _ (aux _ _ ha)

theorem no_events (hs : signs s) : sys s ∉ events := by
  rintro (h|h|h|h)
  · exact good_finite hs h
  · exact good_infinite hs h
  · exact nonneutral hs h
  · exact nocircuit hs h

end Chambers.Circles
