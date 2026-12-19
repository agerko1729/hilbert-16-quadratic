import JettyRear261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
namespace Wing
variable (i:Wing v l u) (h:Basis v) {j a:ℝ}
def f (j b s K y:ℝ):=j*(i.X y-edge v y)-rail v b s K y
theorem hor (h:Basis v) (hy:y∈Ioo l u) (hp:0<y+b*e v) (hf:i.f j b s K y=0):
    deriv (i.f j b s K) y * Q v y (i.X y)=
    (accel v y (i.X y)+s*Q v y (i.X y)/(y+b*e v))*rail v b s K y+j*e v*err v y:=by
  have hd:HasDerivAt (i.f j b s K) _ y:=(((i.law y hy).sub edge_rate).const_mul j).sub (rail_rate hp)
  rw [hd.deriv]
  have hr:j*(i.X y-edge v y)=rail v b s K y:=sub_eq_zero.mp hf
  have hq:0<Q v y (i.X y):=i.pos y hy
  have hv:=h.aiming (i.X y) y
  rw [←hr]
  simp only [neg_div,sub_neg_eq_add]
  linear_combination (norm:=ring_nf) j*hv + j*(div_mul_cancel₀ (P v y (i.X y)) hq.ne')
theorem bound (h:Basis v) (ha:l≤a) (he:0<e v)
    (hb:0≤b) (hk:0<K) (hu:|i.X u-edge v u|<rail v b s K u)
    (hg:∀ y∈Ioo a u,∀ x, |x-edge v y|≤rail v b s K y →
      e v*|err v y| < (accel v y x+s*Q v y x/(y+b*e v))*rail v b s K y):
    ∀ y∈Icc a u,|i.X y-edge v y|≤rail v b s K y:=by
  have hp (y:ℝ) (hy:y∈Icc a u):0<y+b*e v:=
    add_pos_of_pos_of_nonneg ((i.bot.trans_le ha).trans_le hy.1) (mul_nonneg hb he.le)
  have hold (j:ℝ) (hj:|j|=1):∀ y∈Icc a u,i.f j b s K y≤0:=by
    have hc:ContinuousOn (i.f j b s K) (Icc a u):=by
      apply (continuousOn_const.mul ((i.cont.mono (Icc_subset_Icc_left ha)).sub (fun _ _=>edge_rate.continuousAt.continuousWithinAt))).sub
      exact fun _ hy=>(rail_rate (hp _ hy)).continuousAt.continuousWithinAt
    have hs:i.f j b s K u<0:=sub_neg.mpr ((le_abs_self _).trans_lt (by rwa [abs_mul,hj,one_mul]))
    apply backward hc hs
    intro y hy hf
    have ho:0<y+b*e v:=hp y (Ioo_subset_Icc_self hy)
    have ht:0<rail v b s K y:=mul_pos (mul_pos hk he) (Real.rpow_pos_of_pos ho _)
    have hd:|i.X y-edge v y|=rail v b s K y:=by
      have hh:=congrArg abs (sub_eq_zero.mp hf)
      simpa only [abs_mul,hj,one_mul,abs_of_pos ht] using hh
    have hz:y∈Ioo l u:=⟨ha.trans_lt hy.1,hy.2⟩
    apply pos_of_mul_pos_left _ (i.pos y hz).le
    rw [i.hor h hz ho hf]
    have hl:=neg_abs_le (j*e v*err v y)
    rw [abs_mul,abs_mul,hj,abs_of_pos he,one_mul] at hl
    linarith only [hg y hy _ hd.le,hl]
  intro y hy
  have h₁:=hold 1 (by norm_num) _ hy
  have h₂:=hold (-1) (by norm_num) _ hy
  unfold f at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
end Wing
end Chambers.Jetty.Triangle