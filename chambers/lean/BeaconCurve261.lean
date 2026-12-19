import BeaconLevel261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
variable {R n b L:ℝ} {F:ℝ→ℝ}
structure Curve (R:ℝ) (w:ℝ→ℝ):Prop where
  fit:Form w
  d:∀ y>R,deriv w y<0
  dd:∀ y>R,0<deriv (deriv w) y
structure Arc (R:ℝ) (w:ℝ→ℝ) (L n b:ℝ):Prop where
  tilt:b<0
  endAt:w n=w L+b*(n-L)
  left:∀ y∈Ioo R L,w L+b*(y-L)<w y
  mid:∀ y∈Ioo L n,w y<w L+b*(y-L)
  right:∀ y>n,w L+b*(y-L)<w y
theorem Form.slope (hw:Form w) (hx:0<x) (hy:x<y):∃ s∈Ioo x y,w y=w x+deriv w s*(y-x):=by
  obtain ⟨s,hs,he⟩:=exists_hasDerivAt_eq_slope w (deriv w) hy
    (fun z hz=>(hw z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz=>(hw z (hx.trans hz.1)).differentiableAt.hasDerivAt)
  exact ⟨s,hs,by linarith only [(eq_div_iff (sub_pos.mpr hy).ne').mp he]⟩
theorem Curve.falls (hC:Curve R w) (hR:0≤R):StrictAntiOn w (Ioi R):=by
  intro x hx y _ hxy
  obtain ⟨s,hs,he⟩:=hC.fit.slope (hR.trans_lt hx) hxy
  linarith only [he,mul_neg_of_neg_of_pos (hC.d s (hx.trans hs.1)) (sub_pos.mpr hxy)]
theorem Curve.rises (hC:Curve R w) (hR:0≤R):StrictMonoOn (deriv w) (Ioi R):=by
  intro x hx y _ hxy
  obtain ⟨s,hs,he⟩:=(show Form (deriv w) from hC.fit.life 1).slope (hR.trans_lt hx) hxy
  linarith only [he,mul_pos (hC.dd s (hx.trans hs.1)) (sub_pos.mpr hxy)]
theorem Curve.draw (hC:Curve R w) (hR:0≤R) (hL:R<L) (hn:L<n):∃ b,Arc R w L n b:=by
  obtain ⟨s,hs,he⟩:=hC.fit.slope (hR.trans_lt hL) hn
  have hu:=hL.trans hs.1
  refine ⟨_,hC.d _ hu,he,?_,?_,?_⟩
  · intro y hy
    obtain ⟨t,ht,hh⟩:=hC.fit.slope (hR.trans_lt hy.1) hy.2
    have hv:=hC.rises hR (hy.1.trans ht.1) hu (ht.2.trans hs.1)
    linarith only [hh,mul_lt_mul_of_pos_right hv (sub_pos.mpr hy.2)]
  · intro y hy
    rcases le_total y s with hk|hk
    · obtain ⟨t,ht,hh⟩:=hC.fit.slope (hR.trans_lt hL) hy.1
      have hv:=hC.rises hR (hL.trans ht.1) hu (ht.2.trans_le hk)
      linarith only [hh,mul_lt_mul_of_pos_right hv (sub_pos.mpr hy.1)]
    obtain ⟨t,ht,hh⟩:=hC.fit.slope ((hR.trans_lt hL).trans hy.1) hy.2
    have hv:=hC.rises hR hu ((hL.trans hy.1).trans ht.1) (hk.trans_lt ht.1)
    linarith only [he,hh,mul_lt_mul_of_pos_right hv (sub_pos.mpr hy.2)]
  intro y hy
  obtain ⟨t,ht,hh⟩:=hC.fit.slope ((hR.trans_lt hL).trans hn) hy
  have hv:=hC.rises hR hu ((hL.trans hn).trans ht.1) (hs.2.trans ht.1)
  linarith only [he,hh,mul_lt_mul_of_pos_right hv (sub_pos.mpr hy)]
theorem Arc.extend (hz:Arc R w L n b) (hA:R<A/2) (ha:0<A) (hl:A≤L) (hp:0<w L)
    (he:∀ y∈Ioc 0 R,2*w (A/2)≤w y):Arc 0 w L n b:=by
  refine ⟨hz.tilt,hz.endAt,?_,hz.mid,hz.right⟩
  intro y hy
  rcases lt_or_ge R y with hh|hh
  · exact hz.left y ⟨hh,hy.2⟩
  have hi:=hz.left _ ⟨hA,by linarith only [hl,ha]⟩
  linarith only [hi,hp,he y ⟨hy.1,hh⟩,mul_neg_of_neg_of_pos hz.tilt (show 0<y+L-A by linarith only [hy.1,hl])]
def Rise (w:ℝ→ℝ):=Form w ∧ ∀y>0,step w 2 y<0 ∧ 0<step w 3 y
theorem Shape.rise (h₁:Shape 1 w):Rise w:=by
  refine ⟨h₁.1,fun y hy=>?_⟩
  have a:=h₁.2 1 y hy
  have b:=h₁.2 2 y hy
  norm_num at a b
  exact ⟨a,b⟩
theorem Rise.incline (h₁:Rise w) (hl:0<l):Curve 0 (dd w l):=by
  refine ⟨h₁.1.dd _,fun y hy=>?_,fun y hy=>?_⟩
  · have hh:=inherit_sign (s:= -1) h₁.1 1 hl hy (fun z hz=>by simpa using (h₁.2 z hz).1)
    simpa [step] using hh
  have hh:=inherit_sign (s:=1) h₁.1 2 hl hy (fun z hz=>by simpa using (h₁.2 z hz).2)
  simpa [step] using hh

end Chambers.Rock.Beacon
