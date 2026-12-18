import SingleBroad261
import SingleDraw261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine Wheel
structure Gear where
  v : ℝ
  B : ℝ
  a : ℝ
  m : ℝ
  r : ℝ
  u : ℝ
namespace Gear
variable (z : Gear)
def d := 2*z.m+z.r
def gap := z.a+z.r^2-2*z.m*z.r
def shade := z.gap-2*(z.u-z.a)
def data : Pair := ⟨z.v*z.a,z.v,1-2*z.B/z.a,z.r*z.u/z.a,-z.v*z.d,z.v*(z.u-z.a+2*z.m*z.r)⟩
def face := z.data.ride 1 (-z.data.β)
def opposite := z.data.swing.atMark (-1) z.data.β
structure Live : Prop where
  speed : 0<z.v
  amp : 0<z.B
  width : z.B<z.a
  scale : z.a<z.u
  roots : z.m^2<z.u
  other : z.d<0
  split : 2*z.m*z.r<z.a-z.B
  dark : 0<z.r*z.shade

theorem field (ha : z.a≠0) (p : Plane) : vel z.opposite p=
    (-z.v*p.2*(z.a*(p.1+2)-2*z.B-z.r*z.u*p.2),
     z.v*(p.1*(p.1+2)-z.d*(p.1+2)*p.2+(z.u-z.a+2*z.m*z.r)*p.2^2)) := by
  unfold opposite;rw [Pair.spec _ (by norm_num)]
  ext <;> simp [Pair.swing,data] <;>field_simp <;>ring

def k := Real.sqrt z.B
variable {z}
theorem Live.a (h : z.Live) : 0<z.a := h.amp.trans h.width
theorem Live.sqrt (h : z.Live) : z.k^2=z.B := Real.sq_sqrt h.amp.le
theorem Live.k (h : z.Live) : 0<z.k := Real.sqrt_pos.mpr h.amp
theorem Live.model (h : z.Live) : z.data=model z.v z.k (z.a/z.B) (z.m/z.k) (z.r/z.k) (z.u/z.B) := by
  have ha := h.a.ne'
  have hb := h.amp.ne'
  have hk := h.k.ne'
  unfold data d Mixed.model P
  rw [←h.sqrt]
  congr 1 <;> field_simp
theorem Live.broad (h : z.Live) : Broad (z.a/z.B) (z.m/z.k) (z.r/z.k) (z.u/z.B) := by
  refine ⟨(one_lt_div h.amp).mpr h.width,(div_lt_div_iff_of_pos_right h.amp).mpr h.scale,?_,?_,
    div_ne_zero (left_ne_zero_of_mul h.dark.ne') h.k.ne'⟩
  · rw [div_pow,h.sqrt]
    exact (div_lt_div_iff_of_pos_right h.amp).mpr h.roots
  rw [show 2*(z.m/z.k)+z.r/z.k=z.d/z.k by unfold d;ring]
  exact div_neg_of_neg_of_pos h.other h.k

theorem Live.rail (h : z.Live) : z.data.RailData := by rw [h.model];exact h.broad.full h.speed h.k
theorem Live.beta (h : z.Live) : 0<z.data.β := mul_pos_of_neg_of_neg (neg_neg_of_pos h.speed) h.other
theorem Live.angle (h : z.Live) : angularTag (z.data.form 0)=1 := by
  rw [z.data.angle_static 0 (-z.data.β),h.model,wall_eq]
  change (if 0<delta _ then 3 else 1)=1
  rw [ite_eq_right (h.broad.neg h.speed h.k).not_gt]
theorem Live.time (h : z.Live) : 0<tr z.opposite 0 := by
  unfold opposite;rw [Pair.mark_trace (by norm_num),Pair.rate]
  change 0<z.data.β+ -z.data.β*(-1)
  linarith only [h.beta]
theorem base (z : Gear) : vel z.opposite 0=0 := by
  unfold opposite;rw [Pair.spec _ (by norm_num)]
  simp
end Gear
end Chambers.Twin.Branch.Mixed