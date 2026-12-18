import AscendBasinTip261

/-! Adding the ordinate as a coboundary turns
the compensated variation into a nonnegative pressure. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Joint
open Variation (κ b₀)
variable {m : Maps} {p : Params} {D : Point → ℝ} {u : Point} {v : ℝ}

def compete (p : Params) (H : ℝ) : Point := Joint.pure p - (b₀ p+κ p*H) • bias

theorem identity (hp : Area p) (H : ℝ) (z : Plane) :
    let F := p.field
    let b := Variation.B p
    wedge (F.eval z) (Regular.vector p (compete p H) z)+
      wedge (F.eval z) (F.eval z-Retention.jac F z z)/(1+p.A)+
      (b.dx z*(F.eval z).1+b.dy z*(F.eval z).2-F.trace z*b.eval z)=
        -κ p*(z.2*(1+z.2)-H*(F.eval z).2) := by
  let Y := Variation.Y p z
  let F := p.field
  have hD := Variation.determinant p hp.pos.ne' hp.bank.ne' z
  have he : Regular.vector p (compete p H) z=Y-(b₀ p+κ p*H,0)+
      (1/(1+p.A)) • (Retention.jac F z z-(2:ℝ) • F.eval z) := by
    have ha := hp.pos
    have hq := hp.bank
    ext <;> simp [Y,Regular.vector,compete,Joint.pure,bias,Params.direction,Params.k,Params.t,
      Variation.Y,F,Retention.jac,Params.field,Field.eval,Poly.eval,Poly.dx,Poly.dy] <;> field_simp <;> ring
  dsimp only
  rw [he]
  unfold Y F wedge κ
  dsimp
  linear_combination -hD

theorem comparison (h : Regular m p D u) (hp : Area p) (hc : Crash p v)
    (hu : u.2=base p) (hz : D u=0) (hr : Motion.col D rad u=0) :
    (b₀ p+κ p*share p v)*Motion.col D bias u≤Motion.col D (Joint.pure p) u := by
  let F := p.field
  let b := Variation.B p
  let H := share p v
  let q := compete p H
  let z := m.run u
  let w := m.weight p u
  let X := fun t => w t*(κ p*H*(z t).2-(wedge (F.eval (z t)) (m.column u q t)+
    wedge (F.eval (z t)) (z t)/(1+p.A)+b.eval (z t)))
  have hd (t : ℝ) (ht : t∈Icc 0 (m.time u)) :
      HasDerivAt X (w t*κ p*(z t).2*(1+(z t).2-H*F.trace (z t))) t := by
    have dc := h.columnD ht q
    have hs := h.solution ht
    have hw := h.weightD ht
    rw [hu,original] at dc hs hw
    have hh' : HasDerivAt z (Retention.jac F (z t) (z t)+(F.eval (z t)-Retention.jac F (z t) (z t))) t :=
      hs.congr_deriv (by dsimp [F,z];abel)
    have ha := Retention.variation_rate F hs dc
    have hb := (Retention.variation_rate F hs hh').div_const (1+p.A)
    have hh : HasDerivAt (fun t => b.eval (z t)) (b.dx (z t)*(F.eval (z t)).1+b.dy (z t)*(F.eval (z t)).2) t :=
      (Retention.field_rate ⟨b,b⟩ hs).fst
    have hy : HasDerivAt (fun t => (z t).2) (F.eval (z t)).2 t := hs.snd
    apply (hw.fun_mul ((hy.const_mul (κ p*H)).fun_sub ((ha.fun_add hb).fun_add hh))).congr_deriv
    have he := identity hp H (z t)
    dsimp only [w,z,q,F,b] at he ⊢
    linear_combination -m.weight p u t*he
  have hk : 0≤κ p := div_nonneg (neg_nonneg.mpr hp.R_A) hp.pos.le
  have hm : MonotoneOn X (Icc 0 (m.time u)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ha := interior_subset ht
    rw [(hd t ha).deriv]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hk) (h.upper t ha).le)
      (sub_nonneg.mpr (hp.upper_tip hc h hu hz ha))
  have he := hm (left_mem_Icc.mpr h.period_pos.le) (right_mem_Icc.mpr h.period_pos.le) h.period_pos.le
  have h₀ : m.run u 0=m.sec u := h.start.self_of_nhds
  simp only [X,z,w,h.terminal hz q,h.closed hz,Regular.weight_zero,
    weighted_unit h hz hr,h₀,one_mul,hu,original] at he
  have hv : 0≤Motion.col D q u*m.normal p u := by
    unfold Motion.col Maps.normal
    rw [hu,original]
    unfold F wedge at he
    unfold wedge
    dsimp at he ⊢
    linarith only [he]
  have hy := nonneg_of_mul_nonneg_left hv h.orientation
  simpa [Motion.col,q,H,compete] using hy

end Chambers.Ascend.Basin
