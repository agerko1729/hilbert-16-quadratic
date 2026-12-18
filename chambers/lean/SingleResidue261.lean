import SingleDown261
open Set
noncomputable section
namespace Chambers.Tests
open FourCycles
variable {p : Params} {m : Plane}

theorem residual (h : p.oneDirection) (hq : p.q<0) (hm : p.field.eval m=0)
    (hy : 0<m.2) (ht : p.field.trace m≠0) (he : Present p.field m) :
    ∃n,p.field.eval n=0 ∧ 0<n.2 ∧ p.field.trace n*p.field.trace m<0 := by
  obtain ⟨G,hG,hs⟩ := he.resolve_left ht
  have hp := p.saddleRange_of_cases (.inr h)
  obtain ⟨hu,_,hv,_⟩ := sides hp hm hy hG hs
  have hn := negative_alpha h hq hu hG
  have hc := hv hn
  have h' : 0<1+p.A := add_pos zero_lt_one h.1
  have hl : 0<p.R p.A := neg_neg_iff_pos.mp ((div_neg_iff.mp hn).resolve_left
    (fun he => he.2.not_ge h'.le)).1
  have hh : 1+2*p.q≠0 := by intro he;apply h.2.2.1;linarith only [he]
  let g := p.A/(1+2*p.q)
  have hg := div_ne_zero h.1.ne' hh
  let D := fun y:ℝ => p.q*g^2-(1-p.A+y)*g*y+p.C*y^4+p.e*y^3+p.j*y^2
  have ha (y) (hz : y≠0) : D y=y^2*p.R y := by
    unfold D g Params.R Params.xNull;field_simp;ring
  have hb : D 0<0 := by simpa [D] using mul_neg_of_neg_of_pos hq (sq_pos_of_ne_zero hg)
  have hd : 0<D p.A := by rw [ha p.A h.1.ne'];exact mul_pos (sq_pos_of_pos h.1) hl
  have hu : Continuous D := by unfold D;fun_prop
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc h.1.le hu.continuousOn ⟨hb.le,hd.le⟩
  change D y=0 at he
  have hy₁ : 0<y := hy.1.lt_of_ne (fun e => hb.ne (e.symm ▸ he))
  have hy₂ : y<p.A := hy.2.lt_of_ne (fun e => hd.ne' (e ▸ he))
  rw [ha y hy₁.ne'] at he
  have hz := (mul_eq_zero.mp he).resolve_left (sq_pos_of_pos hy₁).ne'
  let n := (p.xNull y,y)
  have ho : p.field.eval n=0 := by
    apply Prod.ext
    · simp [Params.field,Field.eval,Poly.eval,n]
      unfold Params.R at hz;linarith only [hz]
    simp [Params.field,Field.eval,Poly.eval,n,Params.xNull]
    field_simp;ring
  refine ⟨n,ho,hy₁,mul_neg_of_neg_of_pos ?_ hc⟩
  rw [(data hp ho hy₁).2]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hy₂) (by dsimp [n];linarith only [hy₁])) hy₁
end Chambers.Tests