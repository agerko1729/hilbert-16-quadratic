import SurgeSweep261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
namespace Clear
variable (h:Clear q C u)
include h
theorem cA:ContDiffAt ℝ 1 (fun u:Arc=>A q C u.2) u:=by
  unfold A
  fun_prop (disch:=assumption)
theorem cB:ContDiffAt ℝ 1 (fun u:Arc=>B q C u.2) u:=by
  unfold B
  fun_prop (disch:=assumption)
theorem cone:ContDiffAt ℝ 1 (one q C) u:=by
  unfold one e K a b
  fun_prop (disch:=assumption)
theorem ctwo:ContDiffAt ℝ 1 (two q C) u:=by
  unfold two e K a b
  fun_prop (disch:=assumption)
theorem cfront:ContDiffAt ℝ 1 (front q C) u:=by
  have hA:=h.cA
  have hB:=h.cB
  have hn:=(sq_pos_of_pos h.nz).ne'
  unfold front
  fun_prop (disch:=assumption)
theorem cback:ContDiffAt ℝ 1 (back q C) u:=by
  have hB:=h.cB
  have hn:=(sq_pos_of_pos h.nz).ne'
  unfold back
  fun_prop (disch:=assumption)
theorem cdx:ContDiffAt ℝ 1 (dx q C) u:=by
  have hone:=h.cone
  have hfront:=h.cfront
  unfold dx
  fun_prop (disch:=assumption)
theorem cdy:ContDiffAt ℝ 1 (dy q C) u:=by
  have htwo:=h.ctwo
  have hfront:=h.cfront
  unfold dy
  fun_prop (disch:=assumption)
theorem cwx:ContDiffAt ℝ 1 (wx q C) u:=by
  have htwo:=h.ctwo
  have hback:=h.cback
  unfold wx
  fun_prop (disch:=assumption)
theorem cwy:ContDiffAt ℝ 1 (wy q C) u:=by
  have hone:=h.cone
  have hback:=h.cback
  unfold wy
  fun_prop (disch:=assumption)
theorem cbaseP:ContDiffAt ℝ 1 (baseP q C) u:=by
  have hfront:=h.cfront
  have hback:=h.cback
  unfold baseP j K a b
  fun_prop (disch:=assumption)
theorem cbaseQ:ContDiffAt ℝ 1 (baseQ q C) u:=by
  have hfront:=h.cfront
  have hback:=h.cback
  unfold baseQ j K a b
  fun_prop (disch:=assumption)
theorem cX:ContDiffAt ℝ 1 (X q C) u:=by
  have hdx:=h.cdx
  have hwx:=h.cwx
  have hwy:=h.cwy
  unfold X
  fun_prop (disch:=assumption)
theorem cY:ContDiffAt ℝ 1 (Y q C) u:=by
  have hdy:=h.cdy
  have hwx:=h.cwx
  have hwy:=h.cwy
  unfold Y
  fun_prop (disch:=assumption)
theorem cZ:ContDiffAt ℝ 1 (Z q C) u:=by
  have hdx:=h.cdx
  have hdy:=h.cdy
  have hwx:=h.cwx
  have hwy:=h.cwy
  have hbaseP:=h.cbaseP
  unfold Z
  fun_prop (disch:=assumption)
theorem cH:ContDiffAt ℝ 1 (H q C) u:=by
  have hwx:=h.cwx
  have hwy:=h.cwy
  have hbaseQ:=h.cbaseQ
  unfold H
  fun_prop (disch:=assumption)
theorem cΩ:ContDiffAt ℝ 1 (Ω q C) u:=by
  have hX:=h.cX
  have hH:=h.cH
  unfold Ω
  fun_prop (disch:=assumption)
theorem csize:ContDiffAt ℝ 1 (size q C) u:=by
  have hX:=h.cX
  have hH:=h.cH
  have hΩ:=h.cΩ
  have hn:=(mul_pos (show (0:ℝ)<2 by norm_num) h.large).ne'
  have hp:=h.positive.ne'
  unfold size
  fun_prop (disch:=assumption)
theorem cJ:ContDiffAt ℝ 1 (J q C) u:=by
  have hX:=h.cX
  have hsize:=h.csize
  unfold J
  fun_prop (disch:=assumption)
theorem stable:∀ᶠ v in 𝓝 u,Clear q C v:=by
  filter_upwards [h.cB.continuousAt.eventually_const_lt h.nz,h.cH.continuousAt.eventually_const_lt h.large,
    h.cΩ.continuousAt.eventually_const_lt h.positive,h.csize.continuousAt.eventually_const_lt h.height,
    h.cJ.continuousAt.eventually_const_lt h.long] with u a b c d e
  exact ⟨a,b,c,d,e⟩
end Clear
end Sweep
end Chambers.Rock.Surge