import SkiesFlight261

/-! Monotonicity of the physical folded force follows from two
ordered pairs of linear factors on either positive branch. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open FourCycles FourCycles.Perko.Chart FourCycles.Response
variable {c : Perko.Chart} {L : Loop c.field} {r : Visits L}

structure Model (c : Perko.Chart) where
  w : ℝ
  p : ℝ
  q : ℝ
  s : ℝ
  k : 1 < c.q
  P : 0 < p
  Q : q < s
  A : -q < w
  W : 0 < w
  root : ∀ x : ℝ, 0 < x → x^2 * c.R x⁻¹ = c.q*(x-w)*(x+p)*(x+q)*(x+s)
  g : c.g = 1

namespace Model
variable (b : Model c)

def poly (c : Perko.Chart) (x : ℝ) := (2*c.q+1)*x^2-c.d*x-c.B
def right (x : ℝ) := 0 < x ∧ -b.q < x

include b in
theorem damp (x : ℝ) (hx : 0 < x) : x*c.damping x⁻¹ = -poly c x := by
  rw [damping,b.g];unfold poly;field_simp;ring

include b in
theorem k' : 0 < 2*c.q+1 := by linarith only [b.k]

structure Factor where
  u : ℝ
  v : ℝ
  ineq₁ : u < -b.q
  ineq₂ : b.right v
  ineq₃ : v < b.w
  id : ∀ x, poly c x = (2*c.q+1)*(x-v)*(x-u)

theorem factors {v : ℝ} (hb : poly c (-b.q) < 0) (hw : 0 < poly c b.w)
    (hv : b.right v) (hd : poly c v=0) : ∃ a : b.Factor, a.v=v := by
  let u := c.d/(2*c.q+1)-v
  have hi : (2*c.q+1)*(u+v)=c.d := by
    unfold u; rw [sub_add_cancel,mul_div_cancel₀ _ b.k'.ne']
  have he (x : ℝ) : poly c x = (2*c.q+1)*(x-v)*(x-u) := by
    unfold poly at hd ⊢
    linear_combination hd+(x-v)*hi
  rw [he] at hb hw
  have h₁ : u < -b.q := sub_pos.mp (pos_of_mul_neg_right hb
    (mul_neg_of_pos_of_neg b.k' (sub_neg.mpr hv.2)).le)
  have h₂ := pos_of_mul_pos_left hw (sub_pos.mpr (h₁.trans b.A)).le
  exact ⟨⟨u,v,h₁,hv,sub_pos.mp (pos_of_mul_pos_right h₂ b.k'.le),he⟩,rfl⟩

namespace Factor
variable {b : Model c} (a : b.Factor) {x y : ℝ}

def core (x : ℝ) := c.q/(2*c.q+1)*Real.exp ((c.q-1)*Real.log x)*(x+b.p)*(x+b.s)*((x+b.q)/(x-a.u))

theorem core_pos (hx : b.right x) : 0 < a.core x := by
  have hd := div_pos (zero_lt_one.trans b.k) b.k'
  have hq : 0 < x+b.q := by linarith only [hx.2]
  have hs := hq.trans (add_lt_add_right b.Q x)
  exact mul_pos (mul_pos (mul_pos (mul_pos hd (Real.exp_pos _)) (add_pos hx.1 b.P)) hs)
    (div_pos hq (sub_pos.mpr (a.ineq₁.trans hx.2)))

theorem core_le (hx : b.right x) (h : x ≤ y) : a.core x ≤ a.core y := by
  have hp := add_pos hx.1 b.P
  have hd := div_pos (zero_lt_one.trans b.k) b.k'
  have hq : 0 < x+b.q := by linarith only [hx.2]
  have hs := hq.trans (add_lt_add_right b.Q x)
  have hn := sub_pos.mpr (a.ineq₁.trans hx.2)
  have hm := sub_pos.mpr ((a.ineq₁.trans hx.2).trans_le h)
  have hr : (x+b.q)/(x-a.u) ≤ (y+b.q)/(y-a.u) := by
    apply (div_le_div_iff₀ hn hm).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr a.ineq₁).le]
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_log hx.1 h) (sub_pos.mpr b.k).le
  have hp' := hp.trans_le (add_le_add_left h b.p)
  have hs' := hs.trans_le (add_le_add_left h b.s)
  unfold core;gcongr

theorem force_id (hx : b.right x) (hn : x≠a.v) :
    force c x⁻¹ = a.core x * ((x-b.w)/(x-a.v)) := by
  have he : Real.exp ((c.q-1)*Real.log x) = Real.exp (-c.q*Real.log x⁻¹)/x := by
    rw [sub_mul,one_mul,Real.exp_sub,Real.exp_log hx.1,Real.log_inv,neg_mul_neg]
  have hu := sub_pos.mpr (a.ineq₁.trans hx.2)
  have hp := b.damp x hx.1
  rw [a.id] at hp
  have hd : c.damping x⁻¹ = -((2*c.q+1)*(x-a.v)*(x-a.u))/x :=
    (eq_div_iff hx.1.ne').mpr (by rw [mul_comm];exact hp)
  have hr : c.R x⁻¹ = c.q*(x-b.w)*(x+b.p)*(x+b.q)*(x+b.s)/x^2 :=
    (eq_div_iff (pow_ne_zero _ hx.1.ne')).mpr (by rw [mul_comm];exact b.root x hx.1)
  rw [force,core,he,hd,hr]
  field_simp [b.k'.ne',hu.ne',sub_ne_zero.mpr hn,hx.1.ne']

theorem force_pos (hx : b.right x) (hy : x<a.v) : 0 < force c x⁻¹ := by
  rw [a.force_id hx hy.ne]
  exact mul_pos (a.core_pos hx) (div_pos_of_neg_of_neg (sub_neg.mpr (hy.trans a.ineq₃)) (sub_neg.mpr hy))

theorem force_lt (hx : b.right x) (ht : x < y) (hu : y < a.v ∨ a.v < x)
    (h : 0 < force c x⁻¹) : force c x⁻¹ < force c y⁻¹ := by
  have hn : 0 < (x-a.v)*(y-a.v) := by
    rcases hu with hu|hu
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (ht.trans hu)) (sub_neg.mpr hu)
    exact mul_pos (sub_pos.mpr hu) (sub_pos.mpr (hu.trans ht))
  have hi := left_ne_zero_of_mul hn.ne'
  have hj := right_ne_zero_of_mul hn.ne'
  have he : (x-b.w)/(x-a.v) < (y-b.w)/(y-a.v) := by
    apply sub_pos.mp
    rw [show (y-b.w)/(y-a.v) - (x-b.w)/(x-a.v) = (y-x)*(b.w-a.v)/((x-a.v)*(y-a.v)) by field_simp;ring]
    exact div_pos (mul_pos (sub_pos.mpr ht) (sub_pos.mpr a.ineq₃)) hn
  have hy : b.right y := ⟨hx.1.trans ht,hx.2.trans ht⟩
  rw [a.force_id hx (sub_ne_zero.mp hi)] at h ⊢
  rw [a.force_id hy (sub_ne_zero.mp hj)]
  exact (mul_lt_mul_of_pos_left he (a.core_pos hx)).trans_le
    (mul_le_mul_of_nonneg_right (a.core_le hx ht.le) ((pos_of_mul_pos_right h (a.core_pos hx).le).trans he).le)

end Factor
end Model
end Chambers.Skies
