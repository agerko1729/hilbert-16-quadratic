import JettyEnvelope261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
variable {d U a:ℝ}
theorem uniform (he:e v=0) (hs:s∈Ioo 0 1) (hk:0<K) (hd:0<d) (ha:0<a):
    ∀ᶠ w in 𝓝 v,0<e w → ∀ b y,d*e w≤y+b*e w → rail w b s K y<a:=by
  have hc:ContinuousAt (fun w:Space=>K*d^(-s)*e w^(1-s)) v:=
    continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inr (sub_nonneg.mpr hs.2.le))).comp continuousAt_snd)
  have hp:K*d^(-s)*e v^(1-s)<a:=by rw [he,Real.zero_rpow (sub_pos.mpr hs.2).ne',mul_zero];exact ha
  filter_upwards [hc.eventually_lt_const hp] with w hw he b y hy
  apply lt_of_le_of_lt _ hw
  unfold rail
  have hv:=Real.rpow_le_rpow_of_nonpos (mul_pos hd he) hy (neg_nonpos.mpr hs.1.le)
  apply (mul_le_mul_of_nonneg_left hv (mul_pos hk he).le).trans_eq
  rw [Real.mul_rpow hd.le he.le,sub_eq_add_neg,Real.rpow_add he,Real.rpow_one]
  ring
theorem minimum (he:0<e v) (hs:0<s) (hk:0<K) (hy:0<y+b*e v) (hy':y+b*e v≤U):
    e v*(K*U^(-s))≤rail v b s K y:=by
  rw [mul_left_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hy' (neg_nonpos.mpr hs.le)) (mul_pos hk he).le
theorem lower (h:Basis v) (he:0<e v) (hs:s∈Ioo 0 1) (hd:0<d) (ha:0<a)
    (hy:d*e v≤y+b*e v) (hl: -(a*d)≤lag v-b*x) (hi:3*a<weight v s y)
    (hz:|x-edge v y|<a):a<accel v y x+s*Q v y x/(y+b*e v):=by
  have hp:0<y+b*e v:=(mul_pos hd he).trans_le hy
  have hv:x-a≤Q v y x/(y+b*e v):=by
    apply (le_div_iff₀ hp).mpr
    change (x-a)*(y+b*e v)≤y*x+lag v*e v
    linarith only [mul_le_mul_of_nonneg_left hy ha.le,mul_le_mul_of_nonneg_right hl he.le]
  have hc:|s-H v|≤1:=abs_le.mpr ⟨by linarith only [hs.1,h.hi],by linarith only [hs.2,h.lo]⟩
  have hj: -a<(s-H v)*(x-edge v y):=by
    apply (abs_lt.mp ?_).1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans_lt hz
  unfold weight accel at hi
  unfold accel
  rw [mul_div_assoc s]
  linarith only [hi,hj,mul_le_mul_of_nonneg_left hv hs.1.le,mul_lt_mul_of_pos_right hs.2 ha]
end Chambers.Jetty.Triangle