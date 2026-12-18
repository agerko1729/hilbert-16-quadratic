import FlankEntry261
import BinestExtract261
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel Chart
variable {f : Coeff} {p q : Plane}

theorem pack_split {p q : Plane} (hr : Rect f) (hg : f 6=1) (ht : 0<f 3*f 5)
    (h₁ : vel f p=0) (h₂ : vel f q=0) (hy : 0<p.2) (hz : q.2<0)
    (hp : 0<det f p) (hq : 0<det f q) :
    ∃ w : Data,w.Roots ∧ w.F (f 4)=f ∧ w.a=p ∧ w.b=q := by
  have hu := hr.xy h₁
  have hv := hr.xy h₂
  rw [hg] at hu hv
  have ha : 0 < -p.1 := neg_pos.mpr (neg_of_mul_neg_left (by linarith only [hu]) hy.le)
  have hb : 0 < q.1 := pos_of_mul_neg_left (by linarith only [hv]) hz.le
  obtain ⟨hpx,hpy⟩ := hr.point h₁ (by rw [hg];norm_num)
  obtain ⟨hqx,hqy⟩ := hr.point h₂ (by rw [hg];norm_num)
  obtain ⟨w,hA,hB,hX,hY,hw⟩ := pack hr hg ht ha hb
    (by rw [neg_neg]; exact (hr.root hpx).mp (hpy ▸ h₁)) ((hr.root hqx).mp (hqy ▸ h₂))
  let t := f 4
  change w.F t = f at hw
  have hw₁ : w.a = p := by rw [Data.a,hA,neg_neg,←hg,←hpy]
  have hw₂ : w.b = q := by rw [Data.b,hB,←hg,←hqy]
  rw [←hA] at ha;rw [←hB] at hb
  have hm : 0<det (w.F t) w.a := by rw [hw,hw₁];exact hp
  have hn : 0<det (w.F t) w.b := by rw [hw,hw₂];exact hq
  rw [w.detL ha.ne',div_pos_iff_of_pos_right ha] at hm
  rw [w.detR hb.ne',div_pos_iff_of_pos_right hb] at hn
  have hU := pos_of_mul_pos_left (pos_of_mul_pos_left hm (add_pos ha hY).le) (add_pos ha hb).le
  have hV := pos_of_mul_pos_left (pos_of_mul_pos_left hn (add_pos hb hX).le) (add_pos hb ha).le
  exact ⟨w,⟨ha,hb,hX,hY,hU,hV⟩,hw,hw₁,hw₂⟩
end Chambers.Binest