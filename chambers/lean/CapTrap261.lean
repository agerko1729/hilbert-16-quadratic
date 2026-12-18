import AngularCap261

/-! Positive motion stays below the invariant line of the later
field. The only possible pole on this side for the initial
field would have strictly negative radial speed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Limit
variable {f g : Coeff} {d : ℝ} {z : ℝ → Space} {s t : ℝ}

structure StrictOrder (f g : Coeff) : Prop where
  finite : ∀ q, vel g q ≠ 0 → 0 < wedge (vel g q) (vel f q)
  infinite : ∀ q ≠ 0, 0 < wedge (hom g q 0) (hom f q 0)

theorem StrictOrder.weak (h : StrictOrder f g) : Inward f g := by
  intro q
  by_cases he : vel g q = 0
  · simp [he,wedge]
  exact (h.finite q he).le

theorem Cap.trap (h : Cap g d) (hin : StrictOrder f g) (hz : Trajectory f z)
    (hw : 0 < (z s).2) (hp : (affine (z s)).2 < d) (hst : s ≤ t) :
    (affine (z t)).2 < d := by
  rcases hst.eq_or_lt with rfl|hst
  · exact hp
  let L := fun u => d-(affine (z u)).2
  have hd (u : ℝ) : HasDerivAt L (-((z u).2*(vel f (affine (z u))).2)) u :=
    (((hz.affine_rate (hz.height_pos hw u).ne').hasFDerivAt.snd.hasDerivAt).const_sub d).congr_deriv (by simp)
  apply sub_pos.mp
  apply FourCycles.Excursion.upcross (f:=L) hst (fun t _ => (hd t).differentiableAt) _ (sub_nonneg.mpr hp.le)
  intro u _ he
  let x := (affine (z u)).1
  have hv : affine (z u) = (x,d) := Prod.ext rfl (sub_eq_zero.mp he).symm
  have hh := hin.finite (x,d) (h.moving _)
  rw [wedge,h.wall,zero_mul,sub_zero] at hh
  rw [(hd u).deriv,hv]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (hz.height_pos hw _) (neg_of_mul_pos_right hh (h.drift x).le))

theorem Cap.spin_up (h : Cap g d) (hf : Rotor f) (hin : StrictOrder f g)
    (hz : Trajectory f z) (hw : 0 < (z t).2) (hp : (affine (z t)).2 < d)
    (he : spin f (affine (z t)) = 0) :
    0 < deriv (fun u => spin f (affine (z u))) t := by
  have hmov := hz.affine_moving hw.ne'
  have hn : affine (z t) ≠ 0 := fun he => hmov (he.symm ▸ hf.base)
  have hg := h.positive hp.le hn
  obtain ⟨r,hr⟩ := Equator.proportional hn he
  have hv : r ≠ 0 := by rintro rfl; exact hmov (by simpa using hr)
  have ht := hin.weak (affine (z t))
  rw [hr,wedge_scale₂,wedge_flip] at ht
  have hk : r < 0 := by
    rcases lt_or_gt_of_ne hv with hk|hk
    · exact hk
    exact ((mul_neg_of_pos_of_neg hk (neg_neg_of_pos hg)).not_ge ht).elim
  rw [(spin_d hf hz hw he hr).deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hk) (hf.rot _ hn))

theorem Cap.rotates (h : Cap g d) (hf : Rotor f) (hin : StrictOrder f g)
    (hz : Trajectory f z)
    (hw : 0 < (z s).2) (hp : (affine (z s)).2 < d)
    (ha : 0 < spin f (affine (z s))) (hst : s ≤ t) :
    0 < spin f (affine (z t)) := by
  rcases hst.eq_or_lt with rfl|hst
  · exact ha
  let A := fun u => spin f (affine (z u))
  have hd : Differentiable ℝ A := by
    have hh : Differentiable ℝ (spin f) := by unfold spin vel hom wedge; fun_prop
    intro u; exact hh.differentiableAt.comp u (hz.affine_rate (hz.height_pos hw u).ne').differentiableAt
  apply FourCycles.Excursion.upcross (f:=A) hst (fun t _ => hd t) _ ha.le
  intro u hu he
  exact h.spin_up hf hin hz (hz.height_pos hw u) (h.trap hin hz hw hp hu.1) he

theorem Cap.pole (h : Cap g d) (hin : StrictOrder f g) {q : Plane}
    (hn : q ≠ 0) (hm : compact f (q,0) = 0) (hs : q.2 ≤ 0) :
    q.2 < 0 ∧ radial f (q,0) < 0 := by
  have hh := hin.infinite _ hn
  have he : hom f q 0 = radial f (q,0) • q := by
    have h₁ := congrArg (fun p : Space => p.1.1) hm
    have h₂ := congrArg (fun p : Space => p.1.2) hm
    exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)
  rw [he,wedge_scale₂,wedge_flip] at hh
  change 0 < radial f (q,0)*(-ang g q) at hh
  have hneg : q.2 < 0 := by
    rcases hs.lt_or_eq with h'|h'
    · exact h'
    simp [ang,hom,h.horizontal,h'] at hh
  exact ⟨hneg,neg_of_mul_pos_left hh (neg_nonpos.mpr (h.edge hneg).le)⟩

theorem Cap.inside (h : Cap g d) (hin : StrictOrder f g) (hu : UniqueLine f)
    (hz : Trajectory f z) (hw : 0 < (z 0).2) (hp : (affine (z 0)).2 < d) :
    ∀ q ∈ omega z, 0 < q.2 := by
  have he : omega z ⊆ {q : Space | q.1.2 ≤ d*q.2} := by
    apply omega_sub (isClosed_le (continuous_snd.comp continuous_fst) (continuous_const.mul continuous_snd))
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (div_le_iff₀ (hz.height_pos hw t)).mp (h.trap hin hz hw hp ht).le
  have hi {q : Space} (hq : q ∈ edgeLimit z) (heq : compact f q = 0) :
      Affine.sq q.1 = 1 ∧ ang f q.1 = 0 ∧ q.1.2 < 0 ∧ radial f q < 0 := by
    obtain ⟨p,s⟩ := q
    have hs : s = 0 := hq.2
    subst s
    have hu : Affine.sq p = 1 := by simpa [Affine.sq] using (in_disk hz.solution hq.1).1
    have hn : p ≠ 0 := by intro hn; simp [hn,Affine.sq] at hu
    have hh : p.2 ≤ 0 := by simpa using he hq.1
    exact ⟨hu,angular_zero heq,h.pole hin hn heq hh⟩
  have hsame : ∀ q ∈ edgeLimit z, ∀ p ∈ edgeLimit z, compact f q = 0 → compact f p = 0 → q = p := by
    intro q hq p hp heq hep
    obtain ⟨hq₁,hq₂,hq₃,_⟩ := hi hq heq
    obtain ⟨hp₁,hp₂,hp₃,_⟩ := hi hp hep
    rcases Equator.antipodal hq₁ hp₁ (hu _ _ hq₂ hp₂) with h'|h'
    · exact Prod.ext h'.symm (hq.2.trans hp.2.symm)
    rw [h'] at hp₃
    exact ((neg_pos.mpr hq₃).not_gt hp₃).elim
  exact edgeLimit.excluded hz hw fun _ hq => (hi hq (edgeLimit.stationary hz hsame hq)).2.2.2

end Chambers.Wheel
