import BeaconSail261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
open Ascend Ascend.Basin Ascend.Basin.Vale
open FourCycles.One.Stable (Cross)
open Sct.Jump.Wire.Flex (Panel)
open ChamberRight (Homoclinic)
open ChamberLoopGeometry (Data)
open ChamberNegativeAction (result direction)
variable {c:Homoclinic p} {a:Patch→Plane} {Γ:Orbit} {m:Plane} {P:ℝ→ℝ} {b M:ℝ}
def wind (p:Params) (w:ℝ→ℝ) (t b:ℝ):=(t*result p w+b*variance p.q w)/total p.q w
def axis (p:Params) (w:ℝ→ℝ):=mean p.q w/total p.q w
def forceGap (p:Params) (a:Patch→Plane) (x:ℝ) (F:Patch→ℝ) (t b:ℝ):=∃ e j:ℝ,
    input p a x (pack p t b e j)<0 ∧ 0<fderiv ℝ F (code p) (pack p t b e j)
theorem amplify (d:Data Γ c) (hp:Range p) (hi:Index p) (hθ:0≤p.θ) (hal:0<p.α) (hc':0<p.C) (hb:0<p.β)
    (ha:Pin p m a) (hc:Cross p m x) (hs:FourCycles.launch m x∈Γ)
    (hr:ReturnAt p.field Γ P s) (hn:deriv P s=1) (H:Panel (code p) c)
    (hg:axis p d.loop=axis p d.orbit→wind p d.orbit t b<wind p d.loop t b):
    forceGap p a x H.gap t b:=by
  obtain ⟨_,_,ht,ht',_⟩:=ChamberNegativeRank.pair d hp.lower hp.upper hθ hal hr hn
  obtain ⟨⟨K,hK,h⟩,⟨L,hL,h'⟩⟩:=sails d hp hi hθ hal hc' hb ha hc hs hr hn H
  have hy:∃e:ℝ,wind p d.orbit t b+e*axis p d.orbit<wind p d.loop t b+e*axis p d.loop:=by
    rcases eq_or_ne (axis p d.loop) (axis p d.orbit) with he|he
    · exact ⟨0,by simpa using hg he⟩
    let e:=(wind p d.orbit t b-wind p d.loop t b+1)/(axis p d.loop-axis p d.orbit)
    have hz:e*(axis p d.loop-axis p d.orbit)=wind p d.orbit t b-wind p d.loop t b+1:=
      div_mul_cancel₀ _ (sub_ne_zero.mpr he)
    exact ⟨e,by linarith only [hz]⟩
  obtain ⟨e,he⟩:=hy
  obtain ⟨j,hj,hj'⟩:=exists_between he
  have id' (w:ℝ→ℝ) (hv:0<total p.q w):
      (wind p w t b+e*axis p w-j)*total p.q w=t*result p w+b*variance p.q w+e*mean p.q w+(-j)*total p.q w:=by
    unfold wind axis;field_simp;ring
  refine ⟨e,-j,neg_of_mul_neg_right ?_ hK.le,pos_of_mul_pos_right ?_ hL.le⟩
  · rw [h,←id' _ ht];exact mul_neg_of_neg_of_pos (sub_neg.mpr hj) ht
  rw [h',←id' _ ht'];exact mul_pos (sub_pos.mpr hj') ht'
theorem diminish (hl:-(1/2)<q) (hq:q<0) (hM:0<M):∀ᶠ A:ℝ in atTop,
    ∀(p:Params),p.q=q→p.A=A→0<p.C→0<p.α→0≤p.θ→0<p.β→p.β≤(A-1)*M→
    ∀{c:Homoclinic p} {Γ:Orbit} {P:ℝ→ℝ} {x s:ℝ} {m:Plane} {a:Patch→Plane} (d:Data Γ c),
      Index p→Pin p m a→Cross p m x→FourCycles.launch m x∈Γ→ReturnAt p.field Γ P s→deriv P s=1→
      ∀ H:Panel (code p) c,forceGap p a x H.gap 0 (-1):=by
  filter_upwards [separation hl hq hM] with A h p he he' hC ha hθ hb hB c Γ P x s m a d hi ha' hc hs hr hn H
  have hp:Range p:=⟨d.hp.1,by rw [he];linarith only [hl],he.symm ▸ hq⟩
  apply amplify d hp hi hθ ha hC hb ha' hc hs hr hn H
  intro hm
  have hv:=h p he he' hC ha hθ hb.le hB d hr hn hm
  simpa only [wind,zero_mul,neg_one_mul,zero_add,neg_div,neg_lt_neg_iff] using hv

end Chambers.Rock.Beacon
