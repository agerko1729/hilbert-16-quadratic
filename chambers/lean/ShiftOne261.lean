import ShiftRobust261
import OneStrongClean261
import EllipticChart261

/-! One direction at infinity. The nonvanishing horizontal test
depends only on the top homogeneous part, hence works on the
entire secant segment. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {i e t x y : ℝ}

theorem Rider.strong (h : a.Rider e i) (ht : a.precedes i t e)
    (hd : y^2<4*x) (he : Node.Factored (a.form e) x y)
    (hc : Node.Elliptic.code x (a.form e)≠0) (ha : angularTag (a.form e)=1) : a.form t∈U := by
  have hm : Unfold.same (a.form t) (a.form e) := by intro v;simp [form,hom]
  have hf := Node.Elliptic.same_factor hm he
  have hk : angularTag (a.form t)=1 := by simpa [angularTag,form] using ha
  have hv := (Node.Elliptic.code_same (a:=x) hm).trans_ne hc
  obtain ⟨hi,hl⟩ := h.toRailData.inf t
  obtain ⟨M,u,g,_,hp,hr,hq,hA,hP,hj,hB⟩ := Node.Elliptic.chart hd hf hv hi hl hk
  apply h.arrive ht
  apply Tests.Clean.unpush hp
  exact Tests.rect_clean hr hq hA hj (fun he => hP (by linarith only [he])) hB
    (by rw [hp.forward,a.root h.sign,act_zero]) (by rw [(hp.eigenvalues _).1];exact ht.2.1.ne')
    ((h.robust ht).push hp)
end Chambers.Twin.Pair