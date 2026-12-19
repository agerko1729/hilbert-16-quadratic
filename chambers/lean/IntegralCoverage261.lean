import Exact261

/-! Integer representatives in the full coefficient space.
This existence result does not specify an ordering or a list of coefficients. -/
open Set
noncomputable section
namespace Chambers

/-- A field having integer coefficients in the coordinates used by `vel`. -/
def integralField (f : Coeff) : Prop := ∃ a : Fin 12 → ℤ, ∀ k, f k = a k

/-- Approximate in a ball around the field and apply a positive time scaling. -/
theorem joined_integral (f : U) : ∃ g : U, integralField g.val ∧ Joined f g := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp open_U f.val f.property
  let a : Fin 12 → ℤ := fun k => ⌊f.val k / r⌋
  let v : Coeff := fun k => (a k : ℝ) * r
  have hv : v ∈ Metric.ball f.val r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro k
    have hl := (le_div_iff₀ hr).mp (Int.floor_le (f.val k / r))
    have hu := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (f.val k / r))
    rw [Real.dist_eq, abs_lt]
    dsimp [v, a]
    constructor <;> linarith only [hl, hu, hr]
  have hw : JoinedIn U f.val v :=
    ((convex_ball f.val r).isPathConnected ⟨v,hv⟩).joinedIn _ (Metric.mem_ball_self hr) _ hv |>.mono hb
  have hs := hw.trans (joined_scale (hb hv) (inv_pos.mpr hr))
  refine ⟨⟨r⁻¹ • v,hs.target_mem⟩,⟨a,?_⟩,hs.joined_subtype⟩
  intro k
  change r⁻¹ * ((a k : ℝ) * r) = (a k : ℝ)
  field_simp

/-- There is a list of 261 regular integer fields such that every field in
the complement can be joined inside it to precisely one list member. -/
theorem integral_coverage261 :
    ∃ g : Fin 261 → U, (∀ i, integralField (g i).val) ∧
      ∀ f : U, ∃! i, Joined f (g i) := by
  classical
  obtain ⟨e⟩ := enumeration261
  have hit (i : Fin 261) : ∃ g : U, integralField g.val ∧ ConnectedComponents.mk g = e.symm i := by
    obtain ⟨f,hf⟩ := ConnectedComponents.surjective_coe (e.symm i)
    obtain ⟨g,hg,hj⟩ := joined_integral f
    exact ⟨g, hg, (mk_eq_of_joined hj).symm.trans hf⟩
  choose g hg he using hit
  refine ⟨g, hg, fun f => ⟨e (ConnectedComponents.mk f),?_,?_⟩⟩
  · change Joined f (g (e (ConnectedComponents.mk f)))
    rw [joined_iff_component,he,e.symm_apply_apply]
  intro i hi
  rw [joined_iff_component,he] at hi
  rw [hi,e.apply_symm_apply]

end Chambers
