import BinestUpper261
import DuplexPicture261
import BinestWall261

/-! A periodic pivot with a weak companion reaches the same
trace wall as a dual nest. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel Chart
open Offset (Raw)
variable {f : Coeff} {p q : Plane}

theorem extract_pair (hp : Tests.At f p) (hq : Tests.At f q) (hy : 0<p.2) (hz : q.2<0)
    (hN : 0<(raw f).N) (hr : Rect f) (hs : Shape f) (hg : f 6=1) :
    ∃ (w : Data) (t : ℝ), w.Band t ∧ f=w.F t ∧ p=w.a ∧ q=w.b := by
  have h₁ := hp.zero
  have h₂ := hq.zero
  have hu := hr.xy h₁
  have hv := hr.xy h₂
  rw [hg] at hu hv
  have ha : 0 < -p.1 := neg_pos.mpr (neg_of_mul_neg_left (by linarith only [hu]) hy.le)
  have hb : 0 < q.1 := pos_of_mul_neg_left (by linarith only [hv]) hz.le
  have ht : 0 < f 3*f 5 := by
    rcases hs with ⟨ha,hg⟩|⟨ha,_,hb⟩
    · apply mul_pos_of_neg_of_neg ha
      apply neg_of_mul_neg_right (a:=4*(1-f 3)) _ (by linarith only [ha])
      unfold gap at hg;linarith only [hg,sq_nonneg (f 4)]
    exact mul_pos ha hb
  obtain ⟨hpx,hpy⟩ := hr.point h₁ (by rw [hg];norm_num)
  obtain ⟨hqx,hqy⟩ := hr.point h₂ (by rw [hg];norm_num)
  obtain ⟨w,hA,hB,hX,hY,hw⟩ := pack hr hg ht ha hb
    (by rw [neg_neg]; exact (hr.root hpx).mp (hpy ▸ h₁)) ((hr.root hqx).mp (hqy ▸ h₂))
  let t := f 4
  change w.F t = f at hw
  have hw₁ : w.a = p := by rw [Data.a,hA,neg_neg,←hg,←hpy]
  have hw₂ : w.b = q := by rw [Data.b,hB,←hg,←hqy]
  rw [←hA] at ha;rw [←hB] at hb
  have hL : Tests.At (w.F t) w.a := by rw [hw,hw₁];exact hp
  have hR : Tests.At (w.F t) w.b := by rw [hw,hw₂];exact hq
  have hm := hL.det
  have hn := hR.det
  rw [w.detL ha.ne',div_pos_iff_of_pos_right ha] at hm
  rw [w.detR hb.ne',div_pos_iff_of_pos_right hb] at hn
  have hU := pos_of_mul_pos_left (pos_of_mul_pos_left hm (add_pos ha hY).le) (add_pos ha hb).le
  have hV := pos_of_mul_pos_left (pos_of_mul_pos_left hn (add_pos hb hX).le) (add_pos hb ha).le
  rw [←hw] at hN hs
  change 0 < t*w.P*1 at hN
  refine ⟨w,t,⟨⟨⟨ha,hb,hX,hY,hU,hV⟩,?_,by linarith only [hN]⟩,hL.showUp,hR.showUp⟩,hw.symm,hw₁.symm,hw₂.symm⟩
  rcases hs with hs|hs
  · exact .inl hs
  exact .inr ⟨hs.1,hs.2.1⟩

end Chambers.Binest
