import KeelReceive261
import KeelShelf261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

open ChamberKeel (dir)
theorem pull (p:Board v c) (hp:0<fderiv ℝ p.gap v (vector (dir (decode v)))):∀ᶠ t in 𝓝 (0:ℝ), SignType.sign (p.gap (lane v t))=SignType.sign t:=by
  have he:HasFDerivAt p.gap (fderiv ℝ p.gap v) (lane v 0):=by rw [begin];exact p.analytic.differentiableAt.hasFDerivAt
  have hd:=he.comp_hasDerivAt 0 (derivative v 0)
  simpa only [comp_apply,sub_zero] using eventually_nhdsWithin_sign_eq_of_deriv_pos
    (hd.deriv.trans_gt hp) (by rw [comp_apply,begin,p.zero])

theorem Shore.force (h:Shore v) (p:Board v c):0<fderiv ℝ p.gap v (vector (dir (decode v))):=by
  obtain ⟨y,hy,he⟩:=opposite h.well h.wet h.tall.le h.space h.soft
  have hg:=h.well
  have hw:ChamberKeel.Limit (decode v):=⟨⟨hg.bound.1.1,hg.bound.1.2.1,hg.bound.2.1,hg.mode.2.1,hg.bound.2.2.1,
    (mul_le_mul_of_nonneg_right (by linarith only [h.tall]) hg.bound.1.2.2.2.le).trans_lt h.excess,h.excess⟩,h.tall.le⟩
  rw [p.measure];exact hw.pull c h.space hy he
theorem recedes (k:Peak v a) (ha:Shore v)
    (h:∃ᶠ t in 𝓝[<] 0,High (decode (lane v t)) ∧ ∃ x,Solo a (lane v t) x):¬circuit (F v):=by
  intro hi
  obtain ⟨c,p,hp⟩:=panel k ha.tall.le hi
  have ht:Tendsto (lane v) (𝓝[<] 0) (𝓝 v):=by simpa only [begin] using (analytic v 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t,⟨hw,x,hx⟩,hh,he,hneg⟩:=(h.and_eventually ((ht.eventually (toward k p hp)).and
    (((pull p (ha.force p)).filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin))).exists
  exact (sign_eq_neg_one_iff.mp (he.trans (sign_neg hneg))).not_gt (hh hw x hx)

end Chambers.Sct.Jump.Shoal.Keel
