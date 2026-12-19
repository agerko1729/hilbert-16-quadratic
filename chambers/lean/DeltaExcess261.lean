import DeltaMoment261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
namespace Ring
variable (w:Ring v l u) (h:Basis v) {c:ℝ}
def excess (s K c y:ℝ):=w.mark y-Z v y-c*e v/y+rail v 0 s K y
def fault (s K c y:ℝ):=(y-1)*(w.width y-breadth v y)+e v/y*((y-1)*w.width y+c*(1-2*H v))-
    (s-2*H v)*rail v 0 s K y
theorem et (h:Basis v) (hy:y∈Ioo l u):HasDerivAt (w.excess s K c)
    ((w.fault s K c y-2*H v*w.excess s K c y)/y) y:=by
  have hp:=w.i.bot.trans hy.1
  have hd:HasDerivAt (rail v 0 s K) (-s*rail v 0 s K y/y) y:=by
    simpa only [zero_mul,add_zero] using rail_rate (v:=v) (s:=s) (K:=K) (b:=0) (by simpa using hp)
  apply ((((w.derivative h hy).sub (h.Z_rate hp)).sub
    ((hasDerivAt_const y (c*e v)).div (hasDerivAt_id' y) hp.ne')).add hd).congr_deriv
  unfold fault excess
  field_simp;ring
theorem climbs (h:Basis v) (hy:y∈Icc l u) (hu:c*e v/u≤rail v 0 s K u)
    (hh:∀ z∈Ioo y u,w.fault s K c z≤0):0≤w.excess s K c y:=by
  have ht:=w.i.bot.trans_le hy.1
  have hc:ContinuousOn (w.excess s K c) (Icc y u):=by
    apply (((w.reg.mono (Icc_subset_Icc_left hy.1)).sub (fun _ hz=>(h.Z_rate (ht.trans_le hz.1)).continuousAt.continuousWithinAt)).sub
      (continuousOn_const.div continuousOn_id (fun _ hz=>(ht.trans_le hz.1).ne'))).add
    intro z hz
    have h₀:0<z+0*e v:=by simpa using ht.trans_le hz.1
    exact (rail_rate h₀).continuousAt.continuousWithinAt
  have hp:0≤w.excess s K c u:=by unfold excess;rw [w.ends.2];linarith only [h.NZ u,hu]
  apply nonneg_of_mul_nonneg_right _ (Real.rpow_pos_of_pos ht (2*H v))
  apply le_trans (mul_nonneg (Real.rpow_nonneg (ht.trans_le hy.2).le _) hp) (drops ht hy.2 hc ?_)
  intro z hz
  refine ⟨_,w.et h ⟨hy.1.trans_lt hz.1,hz.2⟩,?_⟩
  rw [mul_div_cancel₀ _ (ht.trans hz.1).ne',sub_add_cancel]
  exact hh _ hz
end Ring
end Chambers.Jetty.Triangle