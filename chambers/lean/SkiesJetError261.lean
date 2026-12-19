import SkiesJetRatios261

/-! Hermite interpolation with three coincident nodes at 1 and
the moving right node B. -/
open Set
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
variable (P:Table) {x y : ℝ}
def part := blend (P.g P.p).stack (P.g (P.p+1)).stack P.v
theorem high_part (hx:0<x) : P.part.j x= -P.R x*P.W x := by
  unfold part blend R;dsimp only
  rw [P.g_eq hx,P.g_eq hx];ring
theorem pull : P.part.e₀ P.B<0 := by
  apply P.part.ladder.miss P.gt
  intro y hy
  have ht := zero_lt_one.trans hy.1
  rw [P.high_part ht]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (P.Rpos ⟨ht,hy.2.le⟩)) (P.Wpos ht)
theorem push : 0<P.j.stack.e₀ P.B := by
  apply P.j.stack.ladder.hit P.gt
  intro y hy
  rw [P.j_eq];exact mul_pos (mul_pos P.Kpos (P.Zpos hy.2.le)) (P.Wpos (zero_lt_one.trans hy.1))
def M := P.part.e₀ P.B/P.j.stack.e₀ P.B
theorem neg : P.M<0 := div_neg_of_neg_of_pos P.pull P.push
def full := blend P.part P.j.stack (-P.M)
def compare (x:ℝ) := -P.M*P.K*P.Z x-P.R x
theorem high_full (hx:0<x) : P.full.j x=P.compare x*P.W x := by
  unfold full blend compare;dsimp only
  rw [P.high_part hx,P.j_eq];ring
theorem fall (hx:0<x) (hy:y≤P.B) (ht:x<y) : P.compare y<P.compare x := by
  have he:P.Z y<P.Z x:=by
    unfold Z;linarith only [mul_lt_mul_of_pos_left ht P.power]
  exact sub_lt_sub (mul_lt_mul_of_pos_left he (mul_pos (neg_pos.mpr P.neg) P.Kpos)) (P.Rgain hx hy ht)
theorem switches : Descends P.full.j P.B := by
  intro x hx he
  have ht:=zero_lt_one.trans hx.1
  rw [P.high_full ht] at he
  have hh:=(mul_eq_zero.mp he).resolve_right (P.Wpos ht).ne'
  constructor
  · intro y hy;rw [P.high_full hy.1]
    exact mul_pos (hh ▸ P.fall hy.1 hx.2.le hy.2) (P.Wpos hy.1)
  intro y hy;rw [P.high_full (ht.trans hy.1)]
  exact mul_neg_of_neg_of_pos (hh ▸ P.fall ht hy.2 hy.1) (P.Wpos (ht.trans hy.1))
theorem exact_end : P.full.e₀ P.B=0 := by
  rw [full,Stack.linear,M,neg_mul,div_mul_cancel₀ _ P.push.ne'];ring
theorem sign : Sign P.full.e₀ P.full.e₁ P.full.j P.B :=
  P.full.ladder.sign P.gt P.exact_end P.switches
def G (x:ℝ) := (x-P.A)*(x-P.B)*(x+P.v)
def damping (x:ℝ) := P.G x*x^(-P.p)-P.M*(x-P.h)*x^(-2*P.p)
def poly (x:ℝ) := x*P.full.t x
theorem value (hx:0<x) : P.damping x=x*P.full.f x := by
  unfold damping G full part blend g j Power.stack Power.funOf;dsimp only
  rw [show -(P.p+1)= -P.p-1 by ring,Real.rpow_sub_one hx.ne',Real.rpow_sub_one hx.ne']
  field_simp;ring
theorem rest (hx:0<x) : P.damping x-P.poly x=x*P.full.e₀ x:=by
  rw [P.value hx];unfold poly Stack.e₀;ring
theorem at_end : P.poly P.B=P.M*(P.h-P.B)*P.B^(-2*P.p) := by
  have he:=P.rest (zero_lt_one.trans P.gt)
  rw [P.exact_end,mul_zero,sub_eq_zero] at he
  rw [←he];unfold damping G;ring
end Chambers.Skies.Median.Jet.Table