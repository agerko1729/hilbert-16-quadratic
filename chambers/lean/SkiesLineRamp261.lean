import SkiesLineFits261
import SkiesLandings261

/-! A continuous two-parameter crossing through each of
the three aligned weak examples. Detuning the marked
trace first keeps the whole crossing in the complement. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.LineBridge.Model
open Chambers.Affine Chart Wheel
variable (z : Model)
def w := z.c/z.h
def sl (g : ℝ) := z.d+2*(1+z.w)*g
def mix (g t : ℝ) := 5*g-z.sl g+t
def ramp (g t : ℝ) : Coeff := rect (z.h+z.d*(1+z.w)*g+2*z.w*g^2+g*z.mix g t)
  (z.sl g) (-z.h-z.c-z.d*z.w*g) 2 (z.mix g t) z.c g
def seat (g:ℝ) : Plane := (-g,1)
def Call (g t:ℝ) := z.ramp g t∈U ∧ sizes (z.ramp g t) (seat g)=(1,1)
theorem zero (g t:ℝ) : vel (z.ramp g t) (seat g)=0 := by
  simp [seat,ramp,sl,mix,rect_vel,Prod.ext_iff];ring
theorem clock (g t:ℝ) : tr (z.ramp g t) (seat g)=t := by
  simp [seat,ramp,mix,rect_tr];ring
theorem origin : z.ramp 0 0=z.F := by simp [F,ramp,sl,mix]
theorem cont : Continuous (fun p:Plane=>z.ramp p.1 p.2) := by
  apply continuous_pi
  intro i;fin_cases i <;> simp [ramp,sl,mix,Chart.rect] <;> fun_prop

theorem near (hz : z.Fits) (hs : z.d*z.b≠0) : ∀ᶠ p:Plane in 𝓝 (0,0),0<z.d*z.b*p.2→z.Call p.1 p.2 := by
  have hd := z.first hz.positive
  have hn : Hopf.first z.F mark≠0 := right_ne_zero_of_mul (hd.trans_ne (by rwa [neg_mul,neg_ne_zero]))
  have hv := hz.clean
  have hh := hv.near (Hopf.cubic hv.zero hv.trace hv.positive hn)
  have hc : Continuous (fun p:Plane=> (z.ramp p.1 p.2,seat p.1)) := z.cont.prodMk (continuous_fst.neg.prodMk continuous_const)
  have he : Tendsto (fun p:Plane=> (z.ramp p.1 p.2,seat p.1)) (𝓝 (0,0)) (𝓝 (z.F,mark)) := by
    simpa only [origin,seat,neg_zero,mark] using hc.tendsto (0,0)
  filter_upwards [he.eventually hh] with p hp ht
  apply (hp (z.zero _ _)).2
  rw [clock]
  apply neg_of_mul_neg_right _ (pow_nonneg (Real.sqrt_nonneg z.a) 3)
  linarith only [congrArg (p.2*·) hd,ht]
def Sails (e t:ℝ) := z.Call e t ∧ z.Call (-e) t ∧ JoinedIn U (z.ramp e t) (z.ramp (-e) t)
theorem crossing (hz : z.Fits) {s:ℝ} (hs : 0<z.d*z.b*s) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),z.Sails e (s*e) := by
  have he : ∀ᶠ e in 𝓝 (0:ℝ),∀r∈Icc (-1:ℝ) 1,0<e→z.Call (r*e) (s*e) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r _
    have hc : Continuous (fun p:Plane=>(p.2*p.1,s*p.1)) := by fun_prop
    have hv : Tendsto (fun p:Plane=>(p.2*p.1,s*p.1)) (𝓝 (0,r)) (𝓝 (0,0)) := by
      simpa using hc.tendsto (0,r)
    filter_upwards [hv.eventually (z.near hz (left_ne_zero_of_mul hs.ne'))] with p hp ht
    exact hp ((mul_pos hs ht).trans_eq (mul_assoc _ _ _))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e h he
  have hu := h 1 (by norm_num) he
  have hv := h (-1) (by norm_num) he
  rw [one_mul] at hu;rw [neg_one_mul] at hv
  refine ⟨hu,hv,?_⟩
  have hc : Continuous (fun r:ℝ=>z.ramp (r*e) (s*e)) :=
    z.cont.comp (f:=fun r:ℝ=>(r*e,s*e)) (by fun_prop)
  have hj := Twin.interval hc (show (-1:ℝ)≤1 by norm_num) (fun r hr=>(h r hr he).1)
  simpa only [one_mul,neg_one_mul] using hj.symm
end Chambers.Skies.Median.LineBridge.Model