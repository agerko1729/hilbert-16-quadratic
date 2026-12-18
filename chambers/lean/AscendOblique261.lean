import AscendMedium261
import FourCycles.PositiveDirections

/-! Realization of the oblique chart by affine changes, keeping
track of the sign of the determinant. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Offset (Raw)
open FourCycles.Perko (Mat)
variable (c : FourCycles.Perko.Chart)

def rawOf : Raw := ⟨c.q,c.B,c.C,c.d,c.e,c.j,c.g⟩
theorem spec_raw : field (rawOf c).make = c.field := Tests.spec (rawOf c)

open FourCycles.Perko FourCycles.Horizontal in
theorem oblique_raw {r : ℝ} (h : c.angularRoot r) (hm : r+c.D r≠0) :
    ∃ M u, Pushes M u (rawOf c).make (rawOf (c.oblique r)).make := by
  let F := c.obliqueField r
  let z (x : Plane) : Plane := (x.2,x.1-r*x.2)
  have hs : ∀ x, F.eval (z x)=z (c.field.eval x) := by
    intro x
    apply Prod.ext <;> dsimp [F,z,FourCycles.Perko.Chart.obliqueField,shear,swap,swapPoly,pull,
      mix,FourCycles.Field.eval,FourCycles.Poly.eval] <;> ring
  have hq : F.Y.xy≠0 := by rwa [c.oblique_mixed]
  let M : Matrix2 := ((F.Y.yy,1),(F.Y.xy-r*F.Y.yy,-r))
  have hd : Affine.determinant M = -F.Y.xy := by dsimp [Affine.determinant,M,wedge];ring
  have ha : ∀ x, act M x=(FourCycles.Horizontal.matrix F).apply (z x) := by
    intro x
    apply Prod.ext <;> dsimp [act,M,z,FourCycles.Horizontal.matrix,Mat.apply] <;> ring
  refine ⟨M,offset (linear F),Binest.push_vel (by rw [hd];exact neg_ne_zero.mpr hq) ?_⟩
  intro x
  rw [←field_eval,←field_eval,spec_raw,spec_raw,ha,ha,←hs]
  exact scalar_velocity F (c.oblique_horizontal h) hq (z x)

theorem larger_raw (hq : 1<c.q) (hC : c.C<0) (hp : c.field.positiveDefinite) :
    ∃ (p : Raw) (M : Matrix2) (u : Plane), Pushes M u (rawOf c).make p.make ∧
      0<p.q ∧ p.q<1 ∧ (Tests.chart p).score≤0 := by
  obtain ⟨r,hr,hd⟩ := c.saddle_of_large hq hC
  obtain ⟨hnz,h₁,h₂⟩ := c.oblique_interval hd
  obtain ⟨M,u,hM⟩ := oblique_raw c hr hnz
  let b := c.oblique r
  have hC' := (b.positive_coefficients ((c.obliqueChange hr hnz).positiveDefinite hp)).2
  rcases le_or_gt b.score 0 with hn|hu
  · exact ⟨rawOf b,M,u,hM,h₁,h₂,hn⟩
  have hprod : 0 < (1+2*b.q)^2*b.gap := by
    linarith only [b.score_gap,sq_nonneg b.B,hu]
  have hg := pos_of_mul_pos_right hprod (sq_nonneg _)
  obtain ⟨s,hs,hv⟩ := b.other_root hg (mul_neg_of_pos_of_neg (sub_pos.mpr h₂) hC')
  obtain ⟨hn,h₃,h₄⟩ := b.oblique_interval hv
  obtain ⟨N,v,hN⟩ := oblique_raw b hs hn
  exact ⟨rawOf (b.oblique s),_,_,hM.comp hN,h₃,h₄,(b.switch_score h₁ h₂ hs hv hu).le⟩

end Chambers.Ascend
