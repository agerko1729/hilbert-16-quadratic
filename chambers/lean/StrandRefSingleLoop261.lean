/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberSingleLoop.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefEndpointVariation261
import StrandRefMassBridge261

/-! A positive-index single upper homoclinic, without any
    additional periodic orbit or projection hypotheses. -/
namespace ChamberSingleLoop
noncomputable section
open Set Filter MeasureTheory FourCycles ChamberMassBridge
open ChamberResponse (yA ye yj)
open ChamberTimeIntegral (Column slope eDir jDir clock loop)
open ChamberEndpointVariation (outer Splits)
open ChamberRight (Homoclinic)
open scoped Topology
variable {p : Params} {b x y z : ℝ}

structure Profile (p : Params) : Prop where
  lo : 0 < p.q
  hi : p.q < 1/3
  large : 1 < p.A
  cp : 0 < p.C
  ha : 0 ≤ p.α

theorem Profile.range (H : Profile p) : p.saddleRange :=
  p.saddleRange_of_positive (zero_lt_one.trans H.large) H.lo (by linarith only [H.hi])

private theorem convex (H : Profile p) (hx : 0 < x) (hy : x<y) (hz : y<z) :
    (z-x)*p.R y < (y-x)*p.R z+(z-y)*p.R x := by
  have hA := sub_pos.mpr H.large
  have hp := H.range.1
  have hq := H.lo
  have hc := H.cp
  have ht : 0 < p.t := by unfold Params.t;positivity
  have h₀ := hx.trans hy
  have h₁ := h₀.trans hz
  have hh := sub_pos.mpr (hy.trans hz)
  apply sub_pos.mp
  rw [ChamberLoopGeometry.Negative.chord hx h₀ h₁]
  unfold ChamberLoopGeometry.Negative.T;positivity

theorem region (H : Profile p) (a : ChamberHomoclinic.Path p b) : ChamberHomoclinic.Region p b := by
  have hp := H.range.1
  have hq := H.lo
  have ha : p.R p.A ≤ 0 := by
    have h := H.ha
    unfold Params.α at h
    rw [le_div_iff₀ (by positivity),zero_mul] at h
    exact neg_nonneg.mp h
  refine ⟨H.range,mul_pos hp (inv_pos.mpr (by positivity)),?_,?_⟩
  · intro y hy
    rcases hy.1.eq_or_lt with rfl|ht
    · exact ha
    have hc := convex H hp ht hy.2
    rw [a.saddle,mul_zero,zero_add] at hc
    exact (neg_of_mul_neg_right (hc.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2.le) ha)) (sub_nonneg.mpr a.above.le)).le
  intro y hy
  have hc := convex H hp a.above hy
  rw [a.saddle,mul_zero] at hc
  have hd := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.le) ha
  exact pos_of_mul_pos_right (by linarith only [hc,hd]) (sub_nonneg.mpr a.above.le)

def Y (p : Params) : Column := ⟨yA p,ye p,yj p⟩
def Result (c : Homoclinic p) : Prop :=
  (∀ X : Column, Integrable (clock p c.z 0 X)) ∧
  Splits c ∧ 0 < outer c jDir ∧
  ∃ hp : p.saddleRange,
    let S := -(∫ y in Ioi 0, ChamberLoopBarrier.pole p.q p.A (signed c hp) y)/
        (∫ y in Ioi 0, ChamberLoopBarrier.mass p.q (signed c hp) y)
    0 ≤ S ∧
    (∀ v : ℝ, 0 < v → p.R (-v)=0 → v/(p.A+v)<S) ∧
    slope (outer c) (Y p)=ChamberResponse.b p+ChamberResponse.w p*S

theorem split (H : Profile p) (c : Homoclinic p) {M m d S : ℝ}
    (W : ChamberAscent.Row p.q p.A (signed c H.range) M m d S)
    (I : ChamberAscent.Identity p.q p.A p.α p.β p.θ M m d S) (hM : 0 < M) :
    Result c ∧ (0 < m → 0 < outer c eDir) := by
  have hA := H.range.1
  let hp : ChamberCollision.Basic p := ⟨hA,H.lo,by linarith only [H.hi]⟩
  have hs := slope_signs H.range H.lo H.large H.cp H.ha (lt_add_of_pos_right _ c.top) c.saddle
  let B := pack c H.range (by linarith only [H.lo]) hs.1
  obtain ⟨hI,hY⟩ := ChamberPhysicalRank.bundle hp H.large B W I
  obtain ⟨k,hk,h⟩ := ChamberTimeIntegral.unbounded_solo_of_pos (by linarith only [H.lo])
    H.range B W.nrm.1 W.ave.1 hI
  have hb := ChamberLoopGeometry.bottom c
  let g := k*p.R (p.A-c.M)
  have hg : 0 < g := mul_pos hk hb
  have he (X : Column) : g*outer c X=ChamberTimeIntegral.read B X M m := by
    unfold outer g
    rw [mul_assoc,mul_div_cancel₀ _ hb.ne']
    simpa only [W.nrm.2,W.ave.2] using! (h X).2
  have hj : g*outer c jDir=M := by
    simpa only [ChamberTimeIntegral.read,jDir,zero_mul,one_mul,zero_add,add_zero] using he jDir
  have hh : g*outer c eDir=m := by
    simpa only [ChamberTimeIntegral.read,eDir,zero_mul,one_mul,zero_add,add_zero] using he eDir
  have ho := pos_of_mul_pos_right (hj.symm ▸ hM) hg.le
  obtain ⟨h₀,h₁⟩ := pole c H.range H.lo (by linarith only [H.hi]) H.large H.cp H.ha W
  refine ⟨⟨fun X => (h X).1,ChamberEndpointVariation.splits H.range B (fun X => (h X).1),
    ho,H.range,?_⟩,
    fun hm => pos_of_mul_pos_right (hh.symm ▸ hm) hg.le⟩
  rw [W.reg.2,W.nrm.2,neg_neg]
  refine ⟨div_nonneg h₀ hM.le,fun v hv hr => (lt_div_iff₀ hM).mpr (h₁ v hv hr),?_⟩
  have hu := he (Y p)
  rw [show ChamberTimeIntegral.read B (Y p) M m=ChamberResponse.b p*M+ChamberResponse.w p*S from hY] at hu
  unfold ChamberTimeIntegral.slope
  rw [←mul_div_mul_left _ _ hg.ne',hu,hj]
  field_simp


/-- General weak and strong regime with both lower bounds on β. -/
theorem general (H : ChamberLoopMass.General p) (a : ChamberHomoclinic.Path p b) :
    ∃ (c : Homoclinic p) (t : ℝ), p.A+c.h=b ∧ c.z=(fun s => a.z (s+t)) ∧
      Result c ∧ (p.α=0 → 0 < outer c eDir) := by
  let h : Profile p := ⟨H.q0,H.q1,H.large,H.C,H.alpha⟩
  obtain ⟨c,t,ht,hc,_⟩ := a.retime (region h a)
  obtain ⟨_,M,m,d,S,hW,hI,h₀,h₁⟩ := ChamberMassBridge.physical H c
  obtain ⟨hg,hk⟩ := split h c hW hI h₀
  exact ⟨c,t,ht,hc,hg,fun ha => hk (h₁ ha)⟩

/-- The alternative closed regime needs no lower bound on β
    beyond θ to infer the strictly positive j derivative. -/
theorem closed (H : ChamberLoopMass.Range p.q p.A p.α p.β p.θ) (hC : 0 < p.C)
    (a : ChamberHomoclinic.Path p b) :
    ∃ (c : Homoclinic p) (t : ℝ), p.A+c.h=b ∧ c.z=(fun s => a.z (s+t)) ∧
      Result c ∧ (p.α=0 → p.A*p.θ≤p.β → 0 < outer c eDir) := by
  let h : Profile p := ⟨H.q0,H.q1,by linarith only [H.large],hC,H.alpha⟩
  obtain ⟨c,t,ht,hc,_⟩ := a.retime (region h a)
  obtain ⟨_,M,m,d,S,hW,hI,h₀,h₁⟩ := ChamberMassBridge.closed H hC c
  obtain ⟨hg,hk⟩ := split h c hW hI h₀
  exact ⟨c,t,ht,hc,hg,fun ha hb => hk (h₁ ha hb)⟩

#print axioms general
#print axioms closed

end
end ChamberSingleLoop
