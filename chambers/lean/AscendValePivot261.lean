import AscendValeRates261
import AscendBasinPush261
import AscendBasinSpeed261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles Joint MeasureTheory
variable {m : Maps} {D : Point → ℝ} {u : Point}
theorem unforced (h : Regular m p D u) (hz : D u=0)
    (hr : Motion.col D rad u=0) (hp : Mark p) (hu : u.2=base p) :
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
    have he := identity hp.toArea 0 (z t)
    rw [show compete p 0=pivot p 0 by simp [compete,pivot]] at he
    simp only [Variation.κ,hp.flat,zero_div,neg_zero,zero_mul] at he
    dsimp only [w,z,v,F,b] at he ⊢
    linear_combination m.weight p u t*he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const (μ:=volume))
  have h₀ : m.run u 0=m.sec u := h.start.self_of_nhds
  simp only [intervalIntegral.integral_zero,X,z,w,h.terminal hz v,h.closed hz,
    Regular.weight_zero,weighted_unit h hz hr,h₀,one_mul,hu,original] at he
  have hv : Motion.col D v u*m.normal p u=0 := by
    unfold Motion.col Maps.normal
    rw [hu,original]
    unfold F wedge at he
    unfold wedge
    dsimp at he
    linear_combination he
  exact (mul_eq_zero.mp hv).resolve_right h.orientation.ne'


theorem frame (h : Mark p) {i : ℝ} (hi : 0 ≤ i) :
    ((0:ℝ),wind p i)= -pivot p 0+press p i • (shear+i • bias) := by
  have ha := h.toArea.pos
  ext <;> simp [wind,pivot,Joint.pure,shear,bias,base,Shelf.rate,Bautin.Sky.Press.V,press]
  field_simp;ring

theorem gust (h : Mark p) {v i : ℝ} (g : Crash p v) (hi : 0 ≤ i) :
    speed p v (wind p i)=v^2*press p i*(i-v) := by
  have he := h.toArea.fast g 0
  rw [Variation.κ,h.flat] at he
  simp at he
  have hh : speed p v (-pivot p 0).2=0 := by
    rw [show speed p v (-pivot p 0).2= -speed p v (pivot p 0).2 by simp [speed];ring,he,neg_zero]
  change speed p v ((0:ℝ),wind p i).2=_
  rw [frame h hi,speed_line,hh,speed_line,speed_shear,speed_bias]
  ring

end Chambers.Ascend.Basin.Vale
