import AffineZeros261
import Projective261

/-! Preservation of the *actual* closed cycle discriminant, including
multiplier one and directed circuits on the compactification. -/
open Set Function
open Chambers.Projective
noncomputable section
namespace Chambers.Affine

variable {M : Matrix2} {u : Plane} {f g : Coeff}

theorem Pushes.ambient (h : Pushes M u f g) (z : Space) :
    Projective.ambient g (extFrame M u z) = extFrame M u (Projective.ambient f z) := by
  rw [ext_apply M u (Projective.ambient f z)]
  simp only [Projective.ambient,zero_smul,add_zero]
  exact congrArg (fun p : Plane => (p,(0:ℝ))) (h.action z)

theorem project_affine (hm : determinant M ≠ 0) (z : Space) (he : z.2 ≠ 0) :
    affine (project (extFrame M u) z) = act M (affine z) + u := by
  have hn : z ≠ 0 := fun h => he (by rw [h]; rfl)
  have hr := (rate_pos (ext_left M u hm).injective hn).ne'
  ext <;> simp [affine,project,ext_apply,act] <;> field_simp

theorem angular_zero {f : Coeff} {p : Plane} (he : compact f (p,0) = 0) : ang f p = 0 := by
  have h₁ := congrArg (fun z : Space => z.1.1) he
  have h₂ := congrArg (fun z : Space => z.1.2) he
  change (hom f p 0).1 - radial f (p,0) * p.1 = 0 at h₁
  change (hom f p 0).2 - radial f (p,0) * p.2 = 0 at h₂
  unfold ang
  linear_combination p.1 * h₂ - p.2 * h₁

theorem Pushes.saddles (h : Pushes M u f g) (z : Space) (hs : saddle f z) :
    saddle g (project (extFrame M u) z) := by
  let A := extFrame M u
  have hA : Injective A := (ext_left M u h.nonsingular).injective
  have hW : ∀ p, (A p).2 = p.2 := fun _ => rfl
  have hd := project_disk hA hW hs.1
  have hn := disk_ne hs.1
  have hr := rate_pos hA hn
  have he := project_velocity hA h.ambient hn
  rw [hs.2.1,map_zero] at he
  refine ⟨hd, (smul_eq_zero.mp he.symm).resolve_left hr.ne', ?_⟩
  rcases hs.2.2 with ⟨hw,hdet⟩ | ⟨hw,ht⟩
  · left
    refine ⟨mul_pos (inv_pos.2 hr) hw,?_⟩
    rw [project_affine h.nonsingular z hw.ne', (h.eigenvalues _).2]
    exact hdet
  · right
    obtain ⟨p,w⟩ := z
    change w = 0 at hw
    subst w
    have ha := angular_zero hs.2.1
    have hp : p ≠ 0 := by intro e; apply hn; simp [e]
    have hpos := h.positive_ratio hp ha ht
    let s := (rate A (p,0))⁻¹
    have hq : project (extFrame M u) (p,0) = (s • act M p,0) := by
      simp [project,ext_apply,s,A]
    rw [hq]
    refine ⟨rfl,?_⟩
    rw [turn_scale,radial_scale, mul_mul_mul_comm]
    exact mul_pos (mul_pos (pow_pos (inv_pos.2 hr) _) (pow_pos (inv_pos.2 hr) _)) hpos

theorem Pushes.orbital (h : Pushes M u f g) :
    Transport f g (project (extFrame M u)) (rate (extFrame M u)) :=
  transport (ext_left M u h.nonsingular).injective h.saddles (fun _ => rfl) h.ambient

theorem Pushes.events (h : Pushes M u f g) : f ∈ Chambers.events → g ∈ Chambers.events := by
  rintro (hf | hf | hf | hf)
  · exact Or.inl (h.finite hf)
  · exact Or.inr (Or.inl (h.infinity hf))
  · exact Or.inr (Or.inr (Or.inl (h.orbital.carry_neutral hf)))
  · exact Or.inr (Or.inr (Or.inr (h.orbital.carry_circuit hf)))

theorem continuous_recover {X : Type*} [TopologicalSpace X] {F : X → Space → Plane}
    (h : ∀ z, Continuous (fun x => F x z)) :
    Continuous (fun x => recover (F x)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [recover] <;> fun_prop

theorem change_cont {X : Type*} [TopologicalSpace X]
    {M : X → Matrix2} {u : X → Plane} {f : X → Coeff}
    (hm : Continuous M) (hu : Continuous u) (hf : Continuous f)
    (hn : ∀ x, determinant (M x) ≠ 0) : Continuous (fun x => change (M x) (u x) (f x)) := by
  have hdet : Continuous (fun x => determinant (M x)) := by unfold determinant wedge; fun_prop
  have hi : Continuous (fun x => inv (M x)) := by
    have ha : Continuous (fun x => adj (M x)) := by unfold adj; fun_prop
    exact (hdet.inv₀ hn).smul ha
  have ht : Continuous (fun x => -act (inv (M x)) (u x)) := by unfold act; fun_prop
  have hr : Continuous (fun x => rightPair (f x) (inv (M x)) (-act (inv (M x)) (u x))) := by
    apply continuous_recover
    intro z
    have harg : Continuous (fun x => extFrame (inv (M x)) (-act (inv (M x)) (u x)) z) := by
      simp only [ext_apply,act]
      fun_prop
    unfold Function.comp pairH hom
    fun_prop
  apply continuous_recover
  intro z
  unfold Function.comp act pairH hom
  fun_prop

theorem change_events (hm : determinant M ≠ 0) :
    MapsTo (change M u) Chambers.events Chambers.events :=
  fun f hf => (change_spec M u f hm).events hf

theorem change_discriminant (hm : determinant M ≠ 0) (f : Coeff) :
    change M u f ∈ discriminant ↔ f ∈ discriminant := by
  have all {N : Matrix2} {v : Plane} (hN : determinant N ≠ 0) :
      MapsTo (change N v) discriminant discriminant := by
    apply maps_discriminant _ (change_events hN)
    exact change_cont continuous_const continuous_const continuous_id (fun _ => hN)
  constructor
  · intro h
    have he := all (v := -act (inv M) u) (inv_nondegenerate M hm) h
    rwa [change_inverse f hm] at he
  · exact fun h => all hm h

theorem change_U (hm : determinant M ≠ 0) (f : Coeff) :
    change M u f ∈ U ↔ f ∈ U := not_congr (change_discriminant hm f)

theorem Pushes.regular (h : Pushes M u f g) : g ∈ U ↔ f ∈ U := by
  rw [h.unique (change_spec M u f h.nonsingular)]
  exact change_U h.nonsingular f

end Chambers.Affine
