import AscendShelfTube261
import AscendShelfShort261

/-! On the trace sheet the uncompensated variational
column is a coboundary. Its return response at any
neutral root is exactly zero. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles
variable {m : Maps} {p : Params} {D : Point → ℝ} {u : Point}

private theorem neutral_weight (h : Regular m p D u) (hz : D u=0)
    (hh : Motion.col D rad u=0) : m.weight p u (m.time u)=1 := by
  have he := h.press hz rad (fun _ => 0) continuous_const (by intro z;simp [Regular.vector,rad])
  have hv : m.startForce p rad u= -m.normal p u := by simp [Maps.startForce,Maps.normal,Maps.tangent]
  unfold Motion.col at hh
  simp only [mul_zero,zero_mul,intervalIntegral.integral_zero,hh,hv] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (m.weight p u (m.time u)-1)*m.normal p u=0 by
    linarith only [he])).resolve_right h.orientation.ne')

private theorem identity (hp : LargerSide p) (hh : p.R p.A=0) (z : Plane) :
    let F := p.field
    let b := Variation.B p
    wedge (F.eval z) (Regular.vector p (pivot p 0) z)+
      wedge (F.eval z) (F.eval z-Retention.jac F z z)/(1+p.A)+
      (b.dx z*(F.eval z).1+b.dy z*(F.eval z).2-F.trace z*b.eval z)=0 := by
  let Y := Variation.Y p z
  let F := p.field
  have hD := Variation.determinant p hp.pos.ne' hp.hp.2.2.2 z
  simp only [hh,zero_div,zero_mul,sub_zero] at hD
  have he : Regular.vector p (pivot p 0) z=Y-(Variation.b₀ p,0)+
      (1/(1+p.A)) • (Retention.jac F z z-(2:ℝ) • F.eval z) := by
    have ha := hp.pos
    have hq := hp.left
    ext <;> simp [Y,Regular.vector,pivot,pure,bias,Params.direction,Params.k,Params.t,
      Variation.Y,F,Retention.jac,Params.field,Field.eval,Poly.eval,Poly.dx,Poly.dy] <;> field_simp <;> ring
  dsimp only
  rw [he]
  unfold Y F wedge
  dsimp
  linear_combination -hD

theorem Regular.unforced (h : Regular m p D u) (hz : D u=0)
    (hr : Motion.col D rad u=0) (hp : LargerSide p) (hh : p.R p.A=0) (hu : u.2=base p) :
    Motion.col D (pivot p 0) u=0 := by
  let F := p.field
  let b := Variation.B p
  let v := pivot p 0
  let z := m.run u
  let w := m.weight p u
  let X := fun t => w t*(wedge (F.eval (z t)) (m.column u v t)+
    wedge (F.eval (z t)) (z t)/(1+p.A)+b.eval (z t))
  have hd (t : ℝ) (ht : t∈uIcc 0 (m.time u)) : HasDerivAt X 0 t := by
    rw [uIcc_of_le h.period_pos.le] at ht
    have dc := h.columnD ht v
    have hs := h.solution ht
    have hw := h.weightD ht
    rw [hu,original] at dc hs hw
    have hh' : HasDerivAt z (Retention.jac F (z t) (z t)+(F.eval (z t)-Retention.jac F (z t) (z t))) t :=
      hs.congr_deriv (by dsimp [F,z];abel)
    have ha := Retention.variation_rate F hs dc
    have hb := (Retention.variation_rate F hs hh').div_const (1+p.A)
    have hc : HasDerivAt (fun t => b.eval (z t)) (b.dx (z t)*(F.eval (z t)).1+b.dy (z t)*(F.eval (z t)).2) t :=
      (Retention.field_rate ⟨b,b⟩ hs).fst
    apply (hw.fun_mul ((ha.fun_add hb).fun_add hc)).congr_deriv
    have he := identity hp hh (z t)
    dsimp only [w,z,v,F,b] at he ⊢
    linear_combination m.weight p u t*he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const (μ:=volume))
  have h₀ : m.run u 0=m.sec u := h.start.self_of_nhds
  simp only [intervalIntegral.integral_zero,X,z,w,h.terminal hz v,h.closed hz,
    Regular.weight_zero,neutral_weight h hz hr,h₀,one_mul,hu,original] at he
  have hv : Motion.col D v u*m.normal p u=0 := by
    unfold Motion.col Maps.normal
    rw [hu,original]
    unfold F wedge at he
    unfold wedge
    dsimp at he
    linear_combination he
  exact (mul_eq_zero.mp hv).resolve_right h.orientation.ne'

end Chambers.Ascend.Joint