import SecantDual261

/-! In the chart obtained by dividing by W-aX, the two-focus
family has a polynomial representative of degree three.
On 2c=-3a its divergence is a multiple of y squared.
This chart includes the points at infinity of any candidate network. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dual
open FourCycles (wedge)
variable {a b c : ℝ}

def W (a : ℝ) (p : Space) := p.2-a*p.1.1
def proj (a : ℝ) (p : Space) := (p.1.1/W a p,p.1.2/W a p)

theorem cut_eq (a : ℝ) (p : Space) : Dulac.cut (slope a) p = W a p := by
  simp [Dulac.cut,slope,Angle.along,W,sub_eq_add_neg]

def push (a b c : ℝ) (z : Plane) : Plane :=
  (-((1+a*z.1)*z.2*(1+b*z.2)),z.1+(a-1)*z.1^2-(c+a)*z.2^2-a*b*z.2^3)

theorem push_smooth (a b c : ℝ) : ContDiff ℝ 1 (push a b c) := by
  unfold push
  fun_prop

theorem push_rate {z : ℝ → Space} (h : Trajectory (F a b c) z) (t : ℝ)
    (hn : W a (z t) ≠ 0) :
    HasDerivAt (proj a ∘ z) (-W a (z t) • push a b c (proj a (z t))) t := by
  have hx := h.X t
  have hy := h.Y t
  have hw := (Lyap.Wrate (h.ode t)).sub (hx.const_mul a)
  have hd := (hx.div hw hn).prodMk (hy.div hw hn)
  apply hd.congr_deriv
  unfold W at hn
  have hn' : (z t).2-(z t).1.1*a ≠ 0 := by rwa [mul_comm]
  ext <;> simp [push,proj,W,compact,hom,F,Double.secant] <;> field_simp [hn,hn'] <;> ring

theorem wedge_rate {p : Plane} (hp : vel (F a b c) p = 0) (u : Space)
    (hm : W a (p,1) ≠ 0) (hn : W a u ≠ 0) :
    W a (p,1) * wedge (proj a u-proj a (p,1)) (-W a u • push a b c (proj a u)) =
      Sense.speed (F a b c) p u / (W a u)^2 := by
  rw [←Sense.wedge_speed hp]
  change 1-a*p.1 ≠ 0 at hm
  unfold W at hn
  simp [wedge,Affine.wedge,Sense.vector,proj,push,W,hom,F,Double.secant]
  field_simp
  ring

theorem push_D (a b c : ℝ) (p u : Plane) :
    fderiv ℝ (push a b c) p u =
      (-a*p.2*(1+b*p.2)*u.1-(1+a*p.1)*(1+2*b*p.2)*u.2,
        (1+2*(a-1)*p.1)*u.1-(2*(c+a)*p.2+3*a*b*p.2^2)*u.2) := by
  let z := Flux.ray p u
  have hz : HasDerivAt z u 0 := Flux.ray_deriv _ _ _
  have hp : z 0 = p := by simp [z,Flux.ray]
  have hx : HasDerivAt (fun t => (z t).1) u.1 0 := hz.fst
  have hy : HasDerivAt (fun t => (z t).2) u.2 0 := hz.snd
  have hh := (((hx.const_mul a).const_add 1).fun_mul hy).fun_mul ((hy.const_mul b).const_add 1)
  have hk := ((hx.add ((hx.pow 2).const_mul (a-1))).sub ((hy.pow 2).const_mul (c+a))).sub
    ((hy.pow 3).const_mul (a*b))
  have hd := ((push_smooth a b c).differentiable one_ne_zero (z 0)).hasFDerivAt.comp_hasDerivAt 0 hz
  have he := hd.unique (hh.neg.prodMk hk)
  rw [hp] at he
  rw [he]
  ext <;> simp <;> ring

theorem push_div (h : 2*c = -3*a) (p : Plane) :
    Flux.div (push a b c) p = -4*a*b*p.2^2 := by
  rw [Flux.div,Flux.trace,push_D,push_D]
  dsimp only
  linear_combination -p.2*h

theorem push_mean (h : 2*c = -3*a) (hb : 0 < -4*a*b) (m p : Plane) :
    0 ≤ Flux.mean (push a b c) m (p-m) ∧ (p.2 ≠ 0 → 0 < Flux.mean (push a b c) m (p-m)) := by
  have hs : Flux.smooth (push a b c) m (p-m) := fun _ _ => (push_smooth _ _ _).contDiffAt
  have hp (z) : 0 ≤ Flux.div (push a b c) z := by rw [push_div h]; positivity
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun t ht => mul_nonneg ht.1 (hp _)
  intro hn
  apply intervalIntegral.integral_pos zero_lt_one hs.div
  · exact fun s ht => mul_nonneg ht.1.le (hp _)
  refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
  simpa [Flux.ray,push_div h] using mul_pos hb (sq_pos_of_ne_zero hn)

theorem chart_excludes (ha : 1 < a) (h : b*(a-2*c) < 0) (hc : 2*c = -3*a)
    (hi : ¬badInfinity (F a b c)) (hs : SimpleZeros (F a b c))
    (ht : angularTag (F a b c) = 3) : ¬circuit (F a b c) := by
  intro he
  obtain ⟨N⟩ := network_of_circuit he
  obtain ⟨m,hm⟩ := N.pivot_of_three hi hs ht
  have hb : 0 < -4*a*b := by rw [hc] at h; linarith
  let C := cert ha h
  have hn (u : Space) (hu : u ∈ N.support) : W a (m,1) ≠ 0 ∧ W a u ≠ 0 := by
    have h₁ := C.uncut_side hm.uncut hu
    change 0 < Dulac.cut (slope a) (m,1) * Dulac.cut (slope a) u at h₁
    rw [cut_eq,cut_eq] at h₁
    exact ⟨left_ne_zero_of_mul h₁.ne',right_ne_zero_of_mul h₁.ne'⟩
  let M := proj a (m,1)
  let k := Network.sense (F a b c) m * W a (m,1)
  let V := fun s => k * Flux.flux (push a b c) M (proj a s-M)
  have smooth (s) : Flux.smooth (push a b c) M (proj a s-M) := fun _ _ => (push_smooth _ _ _).contDiffAt
  apply N.strict_no V
  · intro s hs
    have hne := (hn _ (N.knot_mem hs)).2
    have hc : ContinuousAt (proj a) s := by
      have hc : Continuous (W a) := by unfold W; fun_prop
      unfold proj
      fun_prop
    exact continuousAt_const.mul ((smooth s).cont.comp (f:=fun z => proj a z-M)
      (hc.sub continuousAt_const))
  intro i j z e
  let r := fun t => Network.sense (F a b c) m * Sense.speed (F a b c) m (z t) / (W a (z t))^2
  let L := fun t => Flux.mean (push a b c) M (proj a (z t)-M)
  have hu (t) := hn _ (N.track_mem e t)
  have hr (t) : 0 < r t := div_pos (hm.turning e t) (sq_pos_of_ne_zero (hu t).2)
  have hd (t) : HasDerivAt (V ∘ z) (r t*L t) t := by
    have hp := push_rate e.orbit t (hu t).2
    have he : wedge (-W a (z t) • push a b c (proj a (z t))) (push a b c (proj a (z t))) = 0 := by
      simp [wedge]; ring
    apply ((Flux.rate hp (smooth _) he).const_mul k).congr_deriv
    have ht := wedge_rate hm.zero (z t) (hu t).1 (hu t).2
    simp only [comp_apply,k,r,L,M]
    rw [←mul_assoc,mul_assoc (Network.sense _ _),ht,mul_div_assoc]
  refine C.strict_on e.orbit (fun t => (hd t).differentiableAt) (fun t => ?_) (fun t hy => ?_)
  · rw [(hd t).deriv]; exact mul_nonneg (hr t).le (push_mean hc hb _ _).1
  rw [(hd t).deriv]
  exact mul_pos (hr t) ((push_mean hc hb _ _).2 (div_ne_zero hy (hu t).2))

end Chambers.Dual
