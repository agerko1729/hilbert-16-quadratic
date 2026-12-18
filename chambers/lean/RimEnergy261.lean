import RimScan261
import StallTrip261

/-! Energy equations on the bounded radial rim. -/
open Function Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Hyperbola.Scan
open FourCycles (Params)
open FourCycles.Saddle (heightD W S S_deriv)
open Energy
variable {p : Params} {f : Coeff} {K : Set Plane} {d e t : ℝ} (s : Scan p f K d)

theorem other (ht : 0<t) : s.Y t≠p.A := by
  unfold Y
  intro he
  exact mul_ne_zero s.nz ht.ne' (by linarith)

theorem d_cont (p : Params) {y : ℝ} (hy : 0<y) : ContinuousAt (heightD p) y := by
  have hS := (S_deriv p hy).continuousAt
  unfold heightD
  exact (((continuousAt_id.sub continuousAt_const).mul
    (continuousAt_const.add continuousAt_id)).mul hS).div (continuousAt_id.pow 3) (by positivity)

theorem rate (he : e≠0) (he' : e^2=1) (ht : t∈Ioo 0 s.r) :
    HasDerivAt (E (s.move he)) (d*heightD p (s.Y t)*(e*s.move he t-W p (s.Y t))) t := by
  let D := fun t => d*heightD p (s.Y t)*(e*s.move he t-W p (s.Y t))
  have hc := (s.move_cont he).mono Ioo_subset_Icc_self
  have hy : Continuous s.Y := by unfold Y;fun_prop
  have hs : ContinuousOn D (Ioo 0 s.r) := by
    intro t ht
    have hp := s.above (Ioo_subset_Icc_self ht)
    have hw := FourCycles.Saddle.TwoArcs.force_cont s.flow.forward.ne' hp (s.other ht.1)
    exact (continuousWithinAt_const.mul ((d_cont p hp).comp hy.continuousAt).continuousWithinAt).mul
      ((continuousWithinAt_const.mul (hc t ht)).sub (hw.comp hy.continuousAt).continuousWithinAt)
  apply s.ridge.patch (s.flow.has_face s.unit) (mul_ne_zero he s.nz) s.finite
    (show ContinuousOn (E (s.move he)) _ from (hc.pow 2).div_const 2) hs _ ht
  intro x hx hn
  change s.B.X (vel f (s.point he x))≠0 at hn
  have hpath := (s.ridge.tangent (mul_ne_zero he s.nz) hx hn).add_const (center p)
  let v := s.path he x
  let k := (s.B.X (vel f (s.point he x)))⁻¹
  have hq : HasDerivAt (s.path he) (k • p.field.eval v) x := by
    have hv : vel f (s.point he x)=p.field.eval v := s.flow.speed _
    rw [←hv];exact hpath
  have hy : v.2=s.Y x := s.ordinate he (Ioo_subset_Icc_self hx)
  have hp : 0<v.2 := hy.symm ▸ s.above (Ioo_subset_Icc_self hx)
  have hrate := speed_rate s.flow.range hq hp (hy.symm ▸ s.other hx.1)
  have h₁ : k*(p.field.eval v).2=d := by
    rw [show k=(d*(p.field.eval v).2)⁻¹ by unfold k;rw [s.normal]]
    have hm : d*(p.field.eval v).2≠0 := (s.normal he x) ▸ hn
    apply mul_left_cancel₀ s.nz
    rw [mul_left_comm,inv_mul_cancel₀ hm,←pow_two,s.unit]
  have h₂ : k*p.h v.2*speed p v=d*heightD p v.2 := by
    rw [mul_assoc,mul_comm (p.h _),speed_prod _ _ hp,←mul_assoc,h₁]
  have h₃ : e*s.move he x=speed p v := by rw [move,←mul_assoc,←pow_two,he',one_mul]
  have hd : HasDerivAt (s.move he) (e*(k*p.h v.2*(speed p v-W p v.2))) x := hrate.const_mul e
  have hm := (hd.pow 2).div_const 2
  apply hm.congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold D
  rw [←hy,h₃,←h₂]
  linear_combination k*p.h v.2*(speed p v-W p v.2)*h₃

end Chambers.Wheel.Hyperbola.Scan
