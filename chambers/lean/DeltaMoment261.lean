import DeltaEnergy261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
def breadth (v:Space) (y:ℝ):=edge v y+edge (flip v) y
def Z (v:Space) (y:ℝ):= -(B v+B (flip v))/(2*H v)*(1-y/N v)^2
theorem Basis.Z_rate (h:Basis v) (hy:0<y):HasDerivAt (Z v)
    (((y-1)*breadth v y-2*H v*Z v y)/y) y:=by
  apply (((((hasDerivAt_id' y).div_const (N v)).const_sub 1).pow 2).const_mul (-(B v+B (flip v))/(2*H v))).congr_deriv
  simp only [Z,breadth,edge,flip_N,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have ha:=h.lo
  unfold N
  field_simp;ring
theorem Basis.NZ (h:Basis v) (y:ℝ):Z v y≤0:=
  mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_pos h.base.1 h.reverse.base.1).le)
    (mul_pos two_pos h.lo).le) (sq_nonneg _)
theorem drops {D:ℝ→ℝ} {α:ℝ} (hl:0<l) (hu:l≤u) (hc:ContinuousOn D (Icc l u))
    (hd:∀ y∈Ioo l u,∃ a,HasDerivAt D a y ∧ y*a+α*D y≤0):u^α*D u≤l^α*D l:=by
  let V:=fun y:ℝ=>y^α*D y
  have hh:ContinuousOn V (Icc l u):= (show ContinuousOn (fun y:ℝ=>y^α) (Icc l u) from
    fun y hy=>(Real.continuousAt_rpow_const _ _ (Or.inl (hl.trans_le hy.1).ne')).continuousWithinAt).mul hc
  have hv (y:ℝ) (hy:y∈interior (Icc l u)):∃ a,HasDerivAt V a y ∧ a≤0:=by
    rw [interior_Icc] at hy
    obtain ⟨a,ha,hf⟩:=hd _ hy
    have hp:=hl.trans hy.1
    refine ⟨y^(α-1)*(y*a+α*D y),?_,mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hp.le _) hf⟩
    apply (((hasDerivAt_id' y).rpow_const (p:=α) (.inl hp.ne')).mul ha).congr_deriv
    rw [Real.rpow_sub hp,Real.rpow_one];field_simp;ring
  have hr:AntitoneOn V (Icc l u):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hh
    · exact fun y hy=>(hv y hy).choose_spec.1.differentiableAt.differentiableWithinAt
    intro y hy
    obtain ⟨a,ha,hb⟩:=hv y hy
    rwa [ha.deriv]
  exact hr ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu
theorem Ring.nonpos (w:Ring v l u) (h:Basis v) (he:0<e v) (hy:y∈Icc l 1):w.mark y≤0:=by
  have hu:=hy.2.trans w.i.top.le
  apply nonpos_of_mul_nonpos_right _ (Real.rpow_pos_of_pos (w.i.bot.trans_le hy.1) (2*H v))
  apply le_trans (drops w.i.bot hy.1 (w.reg.mono (Icc_subset_Icc_right hu)) ?_)
    (by rw [w.ends.1,mul_zero])
  intro z hz
  have ht:z∈Ioo l u:=⟨hz.1,hz.2.trans_le hu⟩
  have hp:=w.i.bot.trans ht.1
  refine ⟨_,w.derivative h ht,?_⟩
  rw [mul_div_cancel₀ _ hp.ne',sub_add_cancel]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz.2.le.trans hy.2))
    (add_pos zero_lt_one (div_pos he hp)).le) (w.positive ht).le
end Chambers.Jetty.Triangle