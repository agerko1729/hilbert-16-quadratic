import StrandGrowth261

/-! Numerical inequalities for the uniform saddle
    exclusion. All large bounds are independent of C. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
def M (N d:ℝ):=1000*N/d
def toll (N d T:ℝ):=32*M N d*T*(16*N*T)^(1-2*d)
def bounty (r d T Y:ℝ):=K r T Y*(2*Y)^(-2*d)/(8*Y)
structure Rules (d u r N T Y:ℝ):Prop where
  pos:0<d
  next:d<u
  above:u<r
  short:r<1/3
  big:2<N
  size:16*N+N^2/d<T
  low:0<Y
  small:4*Y<1
  square:20*N*T<(r-u)*(K r T Y)^2
  ratio:toll N d T<bounty r d T Y
namespace Rules
variable (h:Rules d u r N T Y)
include h
theorem index:0<r:=h.pos.trans (h.next.trans h.above)
theorem high:16*N<T:=(le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h.pos.le)).trans_lt h.size
theorem long:1<T:=by linarith only [h.big,h.high]
theorem heavy:1<M N d:=by rw [M,lt_div_iff₀ h.pos];linarith only [h.big,h.next,h.above,h.short]
theorem force:2<N ∧ N<K r T Y:=by
  have hK:=Kpos (r:=r) (zero_lt_one.trans h.long) h.low
  have hn:0<N:=by linarith only [h.big]
  have he: (r-u)*(K r T Y)^2≤(K r T Y)^2:=by
    apply mul_le_of_le_one_left (sq_nonneg _)
    linarith only [h.short,h.pos,h.next]
  exact ⟨h.big,by nlinarith only [hK,mul_lt_mul_of_pos_left h.high hn,h.square.trans_le he]⟩
end Rules
theorem Slope.eventually (h:Slope d u r l) (hn:2<N):∀ᶠ T:ℝ in atTop, Rules d u r N T (T^(-l)):=by
  have hN:0<N:=by linarith only [hn]
  have hb:=sub_pos.mpr h.above
  let L:=32*M N d*(16*N)^(1-2*d)*16/(2:ℝ)^(-2*d)
  filter_upwards [eventually_gt_atTop (16*N+N^2/d),eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop h.high).eventually (eventually_gt_atTop 4),
    (tendsto_rpow_atTop (sub_pos.mpr h.power)).eventually (eventually_gt_atTop (80*N/(r-u))),
    (tendsto_rpow_atTop (sub_pos.mpr h.large)).eventually (eventually_gt_atTop L)] with T h₀ ht hl hs hr
  refine ⟨h.pos,h.next,h.above,h.short,hn,h₀,by positivity,?_,?_,?_⟩
  · rw [Real.rpow_neg ht.le,←div_eq_mul_inv,div_lt_one (by positivity)];exact hl
  · have he:=mul_lt_mul_of_pos_left ((div_lt_iff₀ hb).mp hs) ht
    rw [←mul_assoc T _ (r-u),←growth1 ht] at he
    linarith only [he]
  have ha:0<(2:ℝ)^(-2*d):=by positivity
  have hp:0<T*T^(1-2*d):=by positivity
  have he:=mul_lt_mul_of_pos_left ((div_lt_iff₀ ha).mp hr) hp
  unfold toll bounty
  rw [Real.mul_rpow (by positivity:0≤16*N) ht.le,show K r T (T^(-l))*(2*T^(-l))^(-2*d)/(8*T^(-l))=
    K r T (T^(-l))*(2*T^(-l))^(-2*d)/(T^(-l))/8 by ring,growth2 ht]
  linarith only [he]
end Edge
end Chambers.Sct.Jump.Fade
