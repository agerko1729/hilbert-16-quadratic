import ExtremeLower261
import SectorMark261

open Set
noncomputable section
namespace Chambers.Extreme
open Chambers.Sector
variable {p : Params} {v m : Plane}

theorem node_horizontal (hc : p.c ≤ 0) (ha : ang (form p) v = 0)
    (hn : Sector.pole (form p) v < 0) : v.2 = 0 := by
  by_contra h
  have eq : v.1^2+p.b*v.1*v.2+p.c*v.2^2 = 0 := by
    apply (mul_eq_zero.mp (show v.2 * _ = 0 by
      simp [ang,hom,form] at ha
      linear_combination -ha)).resolve_left h
  have hr : radial (form p) (v,0) = v.1 * (v.1^2+v.2^2) := by
    simp [radial,form,hom]; linear_combination v.1*eq
  have ht : turn (form p) v = (2*v.1+p.b*v.2)*(v.1^2+v.2^2) := by
    simp [turn,form]; linear_combination -3*v.1*eq
  have hh : Sector.pole (form p) v = (v.1^2 - p.c*v.2^2) * (v.1^2+v.2^2)^2 := by
    rw [Sector.pole,ht,hr]
    linear_combination (v.1^2+v.2^2)^2*eq
  rw [hh] at hn
  exact hn.not_ge (mul_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)).trans
    (sq_nonneg _))) (sq_nonneg _))

theorem same (hc : p.c ≤ 0) (hm : ∀ a ∈ zeros (form p), m.2 ≤ a.2) :
    ¬ detects split (form p) m := by
  rintro ⟨a,ha,b,hb,_,_,v,he,hf,hg⟩
  have hv := node_horizontal hc he hf
  have ht : area (form p,m,a,b) v = v.1^2 * (a.2-m.2) * (b.2-m.2) := by
    simp [area,Affine.wedge,hv]; ring
  rw [ht] at hg
  exact hg.not_ge (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hm _ ha))) (sub_nonneg.mpr (hm _ hb)))

namespace Witness

theorem uncut : ¬ detects split (form p2) (point 1) := by
  apply same (by norm_num [p2])
  intro a ha
  obtain ⟨x,hx,rfl⟩ := solve ha
  have he : (x-1)*(x+2)*(x+1)*(x+26) = 0 := by
    unfold R p2 at hx; dsimp only at hx; linear_combination hx/2
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at he
  rcases he with ((rfl|rfl)|rfl)|rfl <;> norm_num [point]

theorem cut : detects split (form p5) (point 14) := by
  refine ⟨point 5,?_,point (-2),?_,?_,?_,(1,0),?_,?_,?_⟩ <;>
    norm_num [zeros,vel,hom,form,p5,point,Prod.ext_iff,Sector.pole,turn,radial,ang,area,Affine.wedge]

end Witness
end Chambers.Extreme
