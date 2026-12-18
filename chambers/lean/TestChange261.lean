import TestStrict261
import FourCycles.SmoothChange
open Set
noncomputable section
namespace Chambers.Tests
open FourCycles
variable {F G : Field} {m : Plane} {s t : ℝ}

def Present (F : Field) (m : Plane) :=
  F.trace m = 0 ∨ ∃ Γ, F.PeriodicOrbit Γ ∧ Surrounds Γ m

theorem Present.map (h : Present F m) (u : Conjugacy F G)
    (ht : G.trace (u.map m) = u.scale*F.trace m) : Present G (u.map m) := by
  rcases h with h|⟨Γ,hΓ,hc⟩
  · exact .inl (by rw [ht,h,mul_zero])
  exact .inr ⟨_,u.periodic hΓ,Conjugacy.surrounds_map u.map hc⟩

theorem Signed.pull (u : Conjugacy F G) (hs : ContDiff ℝ 3 u.map)
    (ht : G.trace (u.map m) = u.scale*F.trace m)
    (h : Signed G (u.map m) s) : Signed F m (s*u.scale) := by
  constructor
  · intro X hx Y hy
    have he := h.1 (u.nest hx) (u.nest hy)
    simpa only [preimage_image_eq _ u.map.injective] using congrArg (fun K => u.map ⁻¹' K) he
  intro Γ hΓ hc
  obtain ⟨ha,hb⟩ := h.2 _ (u.periodic hΓ) (Conjugacy.surrounds_map u.map hc)
  rw [ht,←mul_assoc] at ha
  refine ⟨ha,fun P r hP => ?_⟩
  obtain ⟨Q,hQ,he⟩ := u.returnAt hP hs
  have hh := hb _ _ hQ
  rcases he with ⟨hu,rfl⟩|⟨hu,he⟩
  · linarith only [mul_neg_of_pos_of_neg hu hh]
  have hv : 0 < s*(deriv P r-1) := by
    have he' : deriv P r*(s*(deriv Q r-1)) = -s*(deriv P r-1) := by
      linear_combination s*he
    linarith only [he',mul_neg_of_pos_of_neg hP.deriv_pos hh]
  linarith only [mul_neg_of_neg_of_pos hu hv]

theorem Signed.rescale (h : Signed F m s) (ht : 0 < t*s) : Signed F m t := by
  have hr : 0 < t/s := div_pos_iff.mpr (mul_pos_iff.mp ht)
  have he : t/s*s=t := div_mul_cancel₀ t (right_ne_zero_of_mul ht.ne')
  refine ⟨h.1,fun G hG hs => ?_⟩
  obtain ⟨ha,hb⟩ := h.2 _ hG hs
  rw [← he,mul_assoc]
  refine ⟨mul_pos hr ha,fun P r hP => ?_⟩
  rw [mul_assoc]
  exact mul_neg_of_pos_of_neg hr (hb _ _ hP)

theorem Signed.member (h : Signed F m s) (hm : F.eval m=0)
    {Γ : Orbit} (hp : F.PeriodicOrbit Γ) (he : Surrounds Γ m) : Γ ∈ F.hyperbolicNest m := by
  obtain ⟨u⟩ := Retention.section_exists hp
  have hz := (h.2 _ hp he).2 _ _ (u.return_at hp)
  have hh : F.hyperbolic Γ := ⟨_,_,u.return_at hp,sub_ne_zero.mp (right_ne_zero_of_mul hz.ne)⟩
  refine ⟨⟨(u.cycle_iff_isolated hp).mpr ?_,hm,he⟩,hh⟩
  have hd := u.disp_simple hh
  exact (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne hd

end Chambers.Tests
