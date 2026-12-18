import Orbital261
import Projective261
import FourCycles.Peaks
import FourCycles.StraightSection

/-! Central projection and change from affine to compactified time. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers
namespace Lift

abbrev I₃ := ContinuousLinearMap.id ℝ Space
def speed (p : Plane) := Projective.rate I₃ (p,1)
def up (p : Plane) := Projective.project I₃ (p,1)

theorem speed_pos (p : Plane) : 0 < speed p :=
  Projective.rate_pos (A:=I₃) injective_id (by simp)

theorem spec (p : Plane) : up p = (speed p)⁻¹ • (p,1) := rfl

theorem height (p : Plane) : (up p).2 = (speed p)⁻¹ := by simp [spec]

theorem up_disk (p : Plane) : up p ∈ disk :=
  (Projective.disk_iff _).mpr ⟨Projective.project_unit (A:=I₃) injective_id (by simp),
    by rw [height]; exact (inv_pos.mpr (speed_pos p)).le⟩

@[simp] theorem affine_up (p : Plane) : affine (up p) = p := by
  rw [spec]
  ext <;> simp [affine, (speed_pos p).ne',div_eq_mul_inv,mul_comm]

theorem up_inj : Function.Injective up :=
  Function.LeftInverse.injective affine_up

theorem up_affine {z : Space} (hz : z ∈ disk) (hp : 0 < z.2) : up (affine z) = z := by
  have hl : (affine z, (1:ℝ)) = z.2⁻¹ • z := by
    ext <;> simp [affine,div_eq_mul_inv,mul_comm,hp.ne']
  have hs : speed (affine z) = z.2⁻¹ := by
    change Real.sqrt (dot (affine z,1) (affine z,1)) = _
    rw [hl,Projective.dot_both,((Projective.disk_iff z).mp hz).1,mul_one,
      Real.sqrt_sq (inv_pos.mpr hp).le]
  simp [spec,hs,hl,smul_smul,hp.ne']

theorem continuous_speed : Continuous speed := by
  change Continuous (fun p : Plane => Real.sqrt (dot (p,1) (p,1)))
  unfold dot
  fun_prop

theorem continuous_up : Continuous up := by
  have hi := continuous_speed.inv₀ (fun p => (speed_pos p).ne')
  exact hi.smul (continuous_id.prodMk continuous_const)

theorem radial_derivative (p : Space) (hp : p ≠ 0) :
    fderiv ℝ (Projective.project I₃) p p = 0 := by
  have d := Projective.differential (A:=I₃) injective_id hp p
  rw [Projective.differential_rate (A:=I₃) injective_id hp] at d
  let q := Projective.project I₃ p
  let r := Projective.rate I₃ p
  have hu : dot q q = 1 := Projective.project_unit (A:=I₃) injective_id hp
  have he : r • q = p := Projective.project_eq (A:=I₃) injective_id hp
  have ht : dot q p = r := by rw [←he,Projective.dot_scale,hu,mul_one]
  change p = r • _ + dot q p • q at d
  rw [ht,he] at d
  have hr := Projective.rate_pos (A:=I₃) injective_id hp
  exact (smul_eq_zero.mp (add_eq_right.mp d.symm)).resolve_left hr.ne'

theorem up_rate {f : Coeff} {z : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (vel f (z t)) t) :
    HasDerivAt (up ∘ z) (speed (z t) • compact f (up (z t))) t := by
  let p : Space := (z t,1)
  have hp : p ≠ 0 := by simp [p]
  have H := Projective.project_velocity (A:=I₃) injective_id (f:=f) (g:=f) (fun _ => rfl) hp
  rw [Projective.compact_proj f p,map_sub,map_smul,radial_derivative p hp,smul_zero,sub_zero] at H
  have hs := Projective.project_sm (A:=I₃) injective_id hp
  have hr := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq t
    (hz.prodMk (hasDerivAt_const t (1:ℝ))) rfl
  change HasDerivAt (up ∘ z) (fderiv ℝ (Projective.project I₃) p (Projective.ambient f p)) t at hr
  rw [H] at hr
  exact hr

open FourCycles (Loop)
variable {f : Coeff}

theorem clock (L : Loop (field f)) : Speed (speed ∘ L.z) :=
  speed_of_periodic (continuous_speed.comp L.continuous) (fun _ => speed_pos _) L.pos
    (fun t => congrArg speed (L.per t))

def liftLoop (L : Loop (field f)) : ℝ → Space := (up ∘ L.z) ∘ (clock L).iso.symm

theorem lift_ode (L : Loop (field f)) : Trajectory f (liftLoop L) := by
  let h := clock L
  refine ⟨fun _ => up_disk _,?_,?_⟩
  · intro t
    have ho := L.ode (h.iso.symm t)
    rw [field_eval] at ho
    have hh := (up_rate ho).scomp t (h.backwards t)
    rw [smul_smul] at hh
    simpa only [Function.comp_apply,inv_mul_cancel₀ (speed_pos _).ne',one_smul,liftLoop] using hh
  · intro t he
    let s := h.iso.symm t
    have hh : (up (L.z s)).2 ≠ 0 := by rw [height]; exact inv_ne_zero (speed_pos _).ne'
    have hg := (finite_zero hh he).2
    rw [affine_up, ←field_eval] at hg
    exact L.regular _ hg

theorem loop_simple (L : Loop (field f)) (hn : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) :
    InjOn L.z (Ico 0 L.T) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with hl|hl|hl
  · have hh := (L.period_of_hit he.symm) 0
    simp only [zero_add] at hh
    exact (hn _ ⟨sub_pos.mpr hl,by linarith [hx.1,hy.2]⟩ hh).elim
  · exact hl
  · have hh := (L.period_of_hit he) 0
    simp only [zero_add] at hh
    exact (hn _ ⟨sub_pos.mpr hl,by linarith [hy.1,hx.2]⟩ hh).elim

theorem lift_closed (L : Loop (field f)) (hn : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) :
    ClosedOrbit f (liftLoop L) ((clock L).iso L.T) := by
  let h := clock L
  refine ⟨lift_ode L,?_,?_,?_⟩
  · exact h.zero ▸ h.iso.strictMono L.pos
  · intro t
    have hp : Periodic (speed ∘ L.z) L.T := fun t => congrArg speed (L.per t)
    simp only [liftLoop,Function.comp_apply,(clock L).shift hp,L.per ((clock L).iso.symm t)]
  · intro x hx y hy he
    have hmem {s : ℝ} (hs : s ∈ Ico 0 (h.iso L.T)) : h.iso.symm s ∈ Ico 0 L.T := by
      constructor
      · simpa [h.zero_inv] using h.iso.symm.monotone hs.1
      · simpa using h.iso.symm.strictMono hs.2
    exact h.iso.symm.injective (loop_simple L hn (hmem hx) (hmem hy) (up_inj he))

theorem range_lift (L : Loop (field f)) : range (liftLoop L) = up '' range L.z := by
  ext q
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨L.z ((clock L).iso.symm t), mem_range_self _,rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨(clock L).iso t,by simp [liftLoop]⟩

theorem of_periodic {G : Set Plane} (h : (field f).PeriodicOrbit G) :
    ∃ (z : ℝ → Space) (T : ℝ), ClosedOrbit f z T ∧ range z = up '' G := by
  obtain ⟨y,hy,hm,⟨T,hT,hp⟩,rfl⟩ := h
  let L : Loop (field f) := ⟨y,hy,hm,T,hT,hp⟩
  obtain ⟨t,ht,he,hn⟩ := FourCycles.Retention.first_period L
  let R : Loop (field f) := ⟨y,hy,hm,t,ht,he⟩
  exact ⟨_,_,lift_closed R hn,range_lift R⟩

end Lift
end Chambers
