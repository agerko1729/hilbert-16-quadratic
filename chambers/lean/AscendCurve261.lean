import AscendRoots261
import AscendConcave261

/-! A quartic controls monotonicity of the restoring
force divided by the ordinate beyond the damping roots. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
variable {p : Params} {b : Positive.Profile} {y : ℝ}

def curveCost (p : Params) := 2*p.q^2*p.A+(1-p.q)*(1+p.q)*(p.A-1)^2
def curve (p : Params) (y : ℝ) :=
  p.q*(1+p.q)*y^4+curveCost p*y^2+2*(1-p.q)*(1+2*p.q)*p.A*(p.A-1)*y+
    3*(1-p.q)*p.q*p.A^2

theorem curve_eq (hp : p.saddleRange) (hy : y≠0) :
    (1-p.q)*(1+2*p.q)^2*y^2*(p.R y-y*slope p y+p.θ*y^2+Positive.correction p 0)=curve p y := by
  have hk := hp.2.1
  have hv := hp.2.2.2
  have ha := hp.1
  change 1-p.q≠0 at hk
  dsimp [Confinement.slope,c₁,c₂,curve,curveCost,Positive.correction,Params.α,Params.β,Params.θ,Params.γ,
    Params.k,Params.R,Params.xNull,Params.t]
  generalize he : 1+2*p.q=c at hv ⊢
  field_simp
  rw [←he]
  ring

theorem curve_left (ha : 0<p.A) (hq : 0<p.q) (hk : p.q<1)
    (hr : p.A*(1-p.q)≤1+p.q) (hy : y≤ -1) : 0≤curve p y := by
  let s := -1-y
  have hs : 0≤s := sub_nonneg.mpr hy
  have hv : 0≤1+p.q-p.A*(1-p.q) := sub_nonneg.mpr hr
  have hu : 0≤curveCost p := by unfold curveCost;positivity
  have he : curve p y=(1+p.q-p.A*(1-p.q))*(1+p.A+2*(1+p.q+p.q*p.A)*s)+
      s^2*(p.q*(1+p.q)*(s^2+4*s+6)+curveCost p) := by
    unfold curve curveCost s
    ring
  rw [he]
  positivity

theorem curve_right (ha : 0<p.A) (hq : 0<p.q) (hk : p.q<1)
    (hr : 1-p.q≤p.A*(1+p.q)) (hy : p.A≤y) : 0≤curve p y := by
  let s := y-p.A
  have hs : 0≤s := sub_nonneg.mpr hy
  have hv : 0≤p.A*(1+p.q)-(1-p.q) := sub_nonneg.mpr hr
  have hu : 0≤curveCost p := by unfold curveCost;positivity
  have he : curve p y=(p.A*(1+p.q)-(1-p.q))*p.A*(p.A*(1+p.A)+2*(p.A*(1+p.q)+p.q)*s)+
      s^2*(p.q*(1+p.q)*(s^2+4*s*p.A+6*p.A^2)+curveCost p) := by
    unfold curve curveCost s
    ring
  rw [he]
  positivity

theorem curved (h : Positive.Represents p b) (ht : p.θ≤0) (hy : y≠0)
    (hr : 0≤curve p y) : y*slope p y<p.R y := by
  have ha := h.A ▸ b.A_pos
  have hk := h.q ▸ b.q_lt
  have hq := h.q ▸ b.q_pos
  have hp := p.saddleRange_of_positive ha hq hk
  have hv := (curve_eq hp hy).symm ▸ hr
  have hh := nonneg_of_mul_nonneg_right hv (show 0<(1-p.q)*(1+2*p.q)^2*y^2 by positivity)
  have hθ := mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg y)
  have hcor : Positive.correction p 0<0 := by
    rw [h.correction_eq,zero_add,zero_sub]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (neg_neg_of_pos b.ρ_pos)) b.S_pos
  linarith only [hh,hθ,hcor]

end Chambers.Ascend
