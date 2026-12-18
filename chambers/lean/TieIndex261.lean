import SignKey261
open Set
noncomputable section
namespace Chambers.Tie
open Chambers.Affine Chambers.Signs
variable {f g : Coeff} {M : Matrix2} {u v : Plane} {s : ℝ}

def ratio (f : Coeff) (v : Plane) := turn f v / radial f (v,0)
def unit (f : Coeff) (v : Plane) := v ≠ 0 ∧ hom f v 0 = v

theorem Euler (f : Coeff) (v : Plane) :
    turn f v = Affine.sq v*(tr f v-tr f 0) - 3*radial f (v,0) := by
  simp [turn,Affine.sq,tr,radial,hom]; ring

theorem ratio_scale (hs : s ≠ 0) : ratio f (s • v) = ratio f v := by
  have h₁ : turn f (s • v) = s^3 * turn f v := by simp [turn]; ring
  have h₂ : radial f (s • v,0) = s^3 * radial f (v,0) := by simp [radial,hom]; ring
  rw [ratio,ratio,h₁,h₂,mul_div_mul_left _ _ (pow_ne_zero _ hs)]

theorem aligned (h : hom f v 0 = s • v) : radial f (v,0) = s*Affine.sq v := by
  unfold radial
  dsimp only
  rw [h]
  simp [Affine.sq]; ring

theorem unit.rad (h : unit f v) : radial f (v,0) = Affine.sq v := by
  simpa using aligned (s:=1) (by simpa using h.2)

theorem unit.formula (h : unit f v) : ratio f v = tr f v - tr f 0 - 3 := by
  rw [ratio,Euler,h.rad]
  field_simp [(sq_pos h.1).ne']

theorem choose_unit (h : root f v) (hi : LeadingRegular f) :
    ∃ t : ℝ, t ≠ 0 ∧ unit f (t • v) := by
  obtain ⟨s,hs⟩ := Sector.parallel h.1 (show wedge v (hom f v 0) = 0 from h.2)
  have hn : s ≠ 0 := fun he => hi v h.1 (by rw [hs,he,zero_smul])
  refine ⟨s⁻¹,inv_ne_zero hn,smul_ne_zero (inv_ne_zero hn) h.1,?_⟩
  have he : hom f (s⁻¹ • v) 0 = s⁻¹^2 • hom f v 0 := by ext <;> simp [hom] <;> ring
  rw [he,hs,smul_smul,show s⁻¹^2*s=s⁻¹ by field_simp]

variable (h : Pushes M 0 f g)
include h

theorem tr_push (u : Plane) : tr g (act M u) = tr f u := by
  simpa only [add_zero] using (h.eigenvalues u).1

theorem unit_push (hu : unit f u) : unit g (act M u) :=
  ⟨h.act_ne hu.1,by rw [h.boundary,hu.2]⟩

theorem ratio_push (hu : unit f u) : ratio g (act M u) = ratio f u := by
  have hh := tr_push h 0
  rw [act_zero] at hh
  rw [(unit_push h hu).formula,hu.formula,tr_push h,hh]

theorem mate_push (u : Plane) : mate g 0 (act M u) = act M (mate f 0 u) := by
  have ht := tr_push h 0
  have hh := congrArg (fun x => act x u) (h.derivative 0)
  simp only [act_comp,act_zero,add_zero] at ht hh
  rw [trace_mate,trace_mate,act_sub,act_scale,ht,hh]

theorem root_push (hu : root f u) : root g (act M u) :=
  ⟨h.act_ne hu.1,by rw [h.angular,hu.2,mul_zero]⟩

theorem transfer (hu : root f u) :
    ∃ a : ℝ, 0 < a ∧ Sector.pole g (act M u) = a^2*Sector.pole f u ∧
      weight g 0 (act M u) = (a*determinant M)*weight f 0 u := by
  obtain ⟨s,hs⟩ := Sector.parallel hu.1 (show wedge u (hom f u 0) = 0 from hu.2)
  have hh : hom g (act M u) 0 = s • act M u := by rw [h.boundary,hs,act_scale]
  let a := Affine.sq (act M u)/Affine.sq u
  have hp : 0 < a := div_pos (sq_pos (h.act_ne hu.1)) (sq_pos hu.1)
  have he : Affine.sq (act M u) = a*Affine.sq u := (div_mul_cancel₀ _ (sq_pos hu.1).ne').symm
  have hd : radial g (act M u,0) = a*radial f (u,0) := by rw [aligned hh,aligned hs,he]; ring
  have ht : turn g (act M u) = a*turn f u := by
    have hv := tr_push h 0
    rw [act_zero] at hv
    rw [Euler,Euler,tr_push h,hv,hd,he]
    ring
  refine ⟨a,hp,?_,?_⟩
  · rw [Sector.pole,Sector.pole,hd,ht]; ring
  rw [weight,weight,aux,aux,mate_push h,h.boundary,act_wedge,ht]
  ring

end Chambers.Tie
