import DeltaRail261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
variable {a c d U M δ L:ℝ}
theorem Ring.control (w:Ring v l u) (h:Guide v s U M a K c d) (hj:Guide (flip v) s U M a K c d)
    (he:0<e v) (hd:0<d) (hc:0<c) (hδ:δ≤s-2*H v) (hL:0<L)
    (hl:2*(U+1)+2*((U+1)*(2*(M+1))+c)≤δ*L)
    (hy:y∈Ioo l u) (hb:d*e v≤y):w.fault s (L*K) c y≤0:=by
  have hh:=h.get he hd w.i (Ioo_subset_Icc_self hy) hb
  have hr:=hj.get he hd w.j (Ioo_subset_Icc_self hy) hb
  rw [rail_flip] at hr
  have hU:=h.large
  have hM:=h.size
  let m:=(U+1)*(2*(M+1))+c
  let z:=rail v 0 s K y
  have hp:=w.i.bot.trans hy.1
  have ht:=hy.2.trans (h.toBounds.cut he w.i)
  have hz:e v≤z:=h.toBounds.low he hp ht.le
  have hu:|y-1|≤U+1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have hw:|w.width y-breadth v y|≤2*z:=by
    unfold width breadth
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by dsimp only [z];linarith only [hh.1,hr.1])
  have h₁:(y-1)*(w.width y-breadth v y)≤(U+1)*(2*z):=by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hu hw (abs_nonneg _) (by linarith)
  have hj':0<w.width y:=w.positive hy
  have hg:w.width y≤2*(M+1):=by unfold width;linarith only [hh.2.1,hr.2.1]
  have h₂:c*(1-2*H v)≤c:=mul_le_of_le_one_right hc.le (by linarith only [h.basis.lo])
  have hm:0<m:=by unfold m;positivity
  have h₃:e v/y*((y-1)*w.width y+c*(1-2*H v))≤2*z*m:=by
    by_cases hs:y≤1/2
    · have hsz:y≤1:=by linarith only [hs]
      have hv:2*c≤w.width y:=by unfold width;linarith only [hh.2.2 hsz,hr.2.2 hsz]
      have hx: (y-1)*w.width y≤ -c:=by linarith only [mul_le_mul_of_nonneg_right hs hj'.le,hv]
      exact (mul_nonpos_of_nonneg_of_nonpos (div_pos he hp).le (by linarith only [hx,h₂])).trans
        (mul_nonneg (mul_nonneg two_pos.le (he.le.trans hz)) hm.le)
    have hq:e v/y≤2*z:=by
      apply (div_le_iff₀ hp).mpr
      linarith only [hz,mul_le_mul_of_nonneg_right (le_of_not_ge hs) (he.le.trans hz)]
    have h₄: (y-1)*w.width y+c*(1-2*H v)≤m:=add_le_add
      (mul_le_mul ((le_abs_self _).trans hu) hg hj'.le (by linarith)) h₂
    exact (mul_le_mul_of_nonneg_left h₄ (div_pos he hp).le).trans (mul_le_mul_of_nonneg_right hq hm.le)
  have h₄:2*(U+1)+2*m≤(s-2*H v)*L:=hl.trans (mul_le_mul_of_nonneg_right hδ hL.le)
  unfold fault
  rw [rail_mul]
  change _+_-(s-2*H v)*(L*z)≤0
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₄ (he.le.trans hz)]
end Chambers.Jetty.Triangle