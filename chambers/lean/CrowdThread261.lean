import CrowdDry261
import CrowdSlopeLight261
/-! Contract the two secant slopes at the same rate and
the radial coefficient at the square of that rate. The
off-axis slope sublevel interval then contracts, too. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Bench
open SecPair.Base
variable (P : SecPair.Base) (t : ℝ)

def pack := make (t*P.x) P.u (t*P.r) (1-P.u-t^2*W₀ P)
def floorSign := P.d-P.r*P.u^2
def signAt := (1-t^2)*floorSign P+t^2*P.first
theorem pack_x : (pack P t).x=t*P.x := rfl
theorem pack_r : (pack P t).r=t*P.r := rfl
theorem pack_d : (pack P t).d=t*P.d := by unfold d;rw [pack_x,pack_r];ring
theorem pack_u : (pack P t).u=P.u := rfl
theorem pack_a : (pack P t).a=1-P.u-t^2*W₀ P := make_a ..
theorem pack_v : (pack P t).v=t^2*P.v := by
  rw [Inject.vval,pack_u,pack_x,pack_r,pack_a,Inject.vval P];unfold W₀;ring
theorem pack_W : W₀ (pack P t)=t^2*W₀ P := by unfold W₀;rw [pack_a,pack_u];unfold W₀;ring
theorem pack_landing : landing (pack P t)=(1-t^2)*(1-P.u)+t^2*landing P := by
  unfold landing;rw [pack_a,pack_x,pack_r];unfold W₀;ring
theorem at_first : P.first=(1+P.v)*P.d-P.r*P.u*bias P := by
  rw [first_formula];unfold coef bias d a SecWeak.A;ring
theorem pack_first : (pack P t).first=t*signAt P t := by
  unfold signAt floorSign
  rw [at_first,at_first]
  unfold bias;rw [pack_a,pack_v,pack_r,pack_u,pack_d];unfold W₀;ring
theorem pack_one : pack P 1=P := by
  rw [pack,one_mul,one_mul,one_pow,one_mul,show 1-P.u-W₀ P=P.a by unfold W₀;ring,make_self]

structure Thread (P : SecPair.Base) : Prop extends Lobe P where
  slant : P.r≤0
  post : P.d<0
  bring : 0<landing P
  mark : P.first<0
  light : Lit P

variable {P t}
theorem Thread.clean (h : Thread P) : Hopf.Clean P.W 0 :=
  h.toLobe.front_clean h.bring h.slant (dark h.toLobe h.light) h.post h.mark
theorem Thread.available (h : Thread P) : Hopf.available P.W :=
  Node.Elliptic.clean_available h.clean (P.value.trans_lt h.mark)

theorem floor_neg (w : Lobe P) (hr : P.r≤0) (hd : P.d<0) (hf : P.first<0) : floorSign P<0 := by
  unfold floorSign
  rcases lt_or_ge P.x 0 with hx|hx
  · have hh : 0<1-P.u^2 := by nlinarith only [w.thin,w.up]
    unfold d
    linarith only [hx,mul_nonpos_of_nonpos_of_nonneg hr hh.le]
  rw [at_first] at hf
  have hv : P.v<0 := by rw [Inject.vval];linarith only [w.radial,mul_nonpos_of_nonneg_of_nonpos hx hr]
  have hb : P.u<bias P := by unfold bias;linarith only [w.radial,hv]
  linarith only [hf,mul_pos_of_neg_of_neg hv hd,mul_le_mul_of_nonpos_left hb.le (mul_nonpos_of_nonpos_of_nonneg hr w.up.le)]

theorem Thread.narrow (w : Thread P) (ht : t∈Ioc (0:ℝ) 1) : Thread (pack P t) := by
  have hs : 0<t^2 := sq_pos_of_pos ht.1
  have hz : t^2≤1 := by nlinarith only [ht.1,ht.2]
  have hp : P.a≤(pack P t).a := by
    rw [pack_a];have he:=mul_le_mul_of_nonneg_right hz w.toLobe.wp.le
    unfold W₀ at *;linarith only [he]
  refine ⟨⟨?_,w.peg.trans_le hp,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [pack_x,pack_u,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg P.x),w.definite]
  · rw [pack_a,pack_u];exact sub_lt_self _ (mul_pos hs w.toLobe.wp)
  · rw [pack_r];exact mul_nonpos_of_nonneg_of_nonpos ht.1.le w.slant
  · rw [pack_d];exact mul_neg_of_pos_of_neg ht.1 w.post
  · rw [pack_landing]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr w.toLobe.thin.le)) (mul_pos hs w.bring)
  · rw [pack_first]
    apply mul_neg_of_pos_of_neg ht.1
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz)
      (floor_neg w.toLobe w.slant w.post w.mark).le) (mul_neg_of_pos_of_neg hs w.mark)
  intro z he
  let y:=z/t
  have hy : z=t*y := (mul_div_cancel₀ _ ht.1.ne').symm
  rw [hy] at he ⊢
  have hd : cone P y≤0 := by
    apply nonpos_of_mul_nonpos_right _ hs
    unfold cone at *
    rw [pack_d,pack_r,pack_u,pack_v] at he
    linarith only [he,mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (t*y))]
  have ha := w.light y hd
  rw [show lamp (pack P t) (t*y)=(1-t^2)*P.u+t^2*lamp P y by
    unfold lamp bias;rw [pack_d,pack_a,pack_v];unfold W₀;ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hz) w.toLobe.up.le) (mul_pos hs ha)
end Chambers.Fence.Crowd.Bench
