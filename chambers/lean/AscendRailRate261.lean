import AscendRoofTriple261

/-! On the increasing separatrix a positive logarithmic
divergence excludes even a regular interior cycle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p)

def properRate (a : Plane) := (1+p.q)*a.1+u.term a.2*a.2+(1-p.A+p.q*off p)

theorem proper_rate {z : ℝ → Plane} {s : ℝ}
    (hz : HasDerivAt z (p.field.eval (z s)) s) (hs : z s∈u.sector) :
    HasDerivAt (fun t => Real.log (u.span (z t))) (u.properRate (z s)) s := by
  rw [Ascend.evalu] at hz
  have hx : HasDerivAt (fun t => (z t).1) (vel (model p) (z s)).1 s := hz.fst
  have hy : HasDerivAt (fun t => (z t).2) (vel (model p) (z s)).2 s := hz.snd
  have ht := (u.tangent_rate hs.1).comp s hy
  have hv : HasDerivAt (fun t => u.span (z t)) (u.properRate (z s)*u.span (z s)) s := by
    apply (((ht.fun_mul (hy.pow 2)).fun_add ((hx.const_sub (off p)).fun_mul hy)).sub_const (dip p)).congr_deriv
    rw [properRate,←u.cofactor _ hs.1]
    dsimp
    have h₁ : 0<(z s).2 := hs.1
    field_simp;ring
  exact (hv.log hs.2.ne').congr_deriv (mul_div_cancel_right₀ _ hs.2.ne')

theorem proper_lt (h : u.firstValue≤slope u.b) (hl : p.q*p.t/p.k<u.firstValue)
    {a : Plane} (hy : 0<a.2) :
    (1+2*p.q)*u.properRate a<(1+p.q)*p.field.trace a := by
  have hq := u.good.positive
  have hk : 0<p.k := sub_pos.mpr u.good.upper
  have ha := (div_lt_iff₀ hk).mp (hl.trans_le (u.tangent_over h hy))
  have hd : 0<p.k*u.tangent a.2+u.ratioTerm a.2-p.q*p.t := by
    linarith only [ha,u.ratio_nonneg h hy]
  have hh : (1+p.q)*p.field.trace a-(1+2*p.q)*u.properRate a=
      (1+2*p.q)*(p.k*u.tangent a.2+u.ratioTerm a.2-p.q*p.t)*a.2 := by
    simp only [properRate,term,off,Params.t,Params.field,FourCycles.Field.trace,FourCycles.Poly.dx,FourCycles.Poly.dy]
    field_simp;ring
  exact sub_pos.mp (hh.symm ▸ mul_pos (mul_pos (by positivity) hd) hy)

theorem log_trace (h : u.firstValue≤slope u.b) (hl : p.q*p.t/p.k<u.firstValue)
    {z : ℝ → Plane} {T : ℝ} (hT : 0<T) (hz : ∀ t,HasDerivAt z (p.field.eval (z t)) t)
    (he : z T=z 0) (hs : ∀ t, z t∈u.sector) :
    0<∫ t in 0..T,p.field.trace (z t) := by
  let F := fun s => (1+p.q)*(∫ t in 0..s,p.field.trace (z t))-(1+2*p.q)*Real.log (u.span (z s))
  have hc : Continuous (fun t => p.field.trace (z t)) := by
    have hv : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
    simp only [Params.field,FourCycles.Field.trace,FourCycles.Poly.dx,FourCycles.Poly.dy]
    fun_prop
  have hh : StrictMono F := by
    apply strictMono_of_deriv_pos
    intro t
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hf : HasDerivAt F ((1+p.q)*p.field.trace (z t)-(1+2*p.q)*u.properRate (z t)) t :=
      (hd.const_mul _).fun_sub ((u.proper_rate (hz t) (hs t)).const_mul _)
    rw [hf.deriv];exact sub_pos.mpr (u.proper_lt h hl (hs t).1)
  have hv := hh hT
  simp only [F,he,intervalIntegral.integral_same,mul_zero,sub_lt_sub_iff_right] at hv
  exact pos_of_mul_pos_right hv (by linarith only [u.good.positive])

end Chambers.Bautin.Sky.Flight