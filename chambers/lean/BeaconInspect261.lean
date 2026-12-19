import BeaconBelow261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
open Ascend Ascend.Basin
variable {v:Patch} {D Z n:ℝ}
theorem contains (hl:-(1/2)<q) (_hu:q<0) (hy:y∈Ioo (0:ℝ) 1) (t:ℝ):
    ContinuousOn (fun z:Patch=>light (Basin.form z) t y) (cage q D Z):=by
  let g(z:Patch):=ray (1+q) y*U (Basin.form z) y-(Basin.form z).α*ray (1+q) z.2.1*cap q z.2.1 y+(-t)*discard q y
  have hg:ContinuousOn g (cage q D Z):=by
    intro v hv
    obtain ⟨he,h⟩:=cage_base hv
    have hh:0<v.2.1:=by linarith only [h]
    have hp:0<1+2*v.1.1:=by rw [he];linarith only [hl]
    have hx:y-v.2.1≠0:=by linarith only [hy.2,h]
    have hA:ContinuousAt (fun z:Patch=>ray (1+q) z.2.1) v:=(ray_reg hh).continuousAt.comp (f:=fun z:Patch=>z.2.1) continuousAt_snd.fst
    have h₀:ContinuousAt (fun z:Patch=>(Basin.form z).α) v ∧
        ContinuousAt (fun z:Patch=>(Basin.form z).β) v:=by
      unfold Params.α Params.β Params.R
      simp only [Params.xNull_eq,Params.t,Basin.form]
      constructor <;> fun_prop (disch:=positivity)
    have ha:=h₀.1
    have hb:=h₀.2
    have hi:ContinuousAt g v:=by
      have :=hy.1
      unfold g U cap
      simp only [Basin.form,Params.t] at ha hb ⊢
      fun_prop (disch:=positivity)
    exact hi.continuousWithinAt
  apply hg.congr
  intro v hv
  obtain ⟨he,h⟩:=cage_base hv
  have hn:y≠(Basin.form v).A:=by change y≠v.2.1;linarith only [hy.2,h]
  have hf:=analytic_first (p:=Basin.form v) (show 0<v.2.1 by linarith only [h]) hy.1 hn
  change (Basin.form v).q=q at he
  simp only [he,light,g] at *
  exact congrArg (· + (-t)*discard q y) (eq_sub_of_add_eq hf)

set_option maxHeartbeats 1000000 in
theorem chordBound (hl:-(1/2)<q) (hu:q<0) (he:e∈Ioo (0:ℝ) 1) (D Z t:ℝ):
    ∃ B> (0:ℝ),∀p:Params,code p∈cage q D Z→Rise (light p t)→
      ∀l L n:ℝ,e≤l→l<L→L<n→ -B <chord (light p t) l L n:=by
  let a:=e/4
  let b:=e/2
  let c:=3*e/4
  have hz:0<a ∧ a<b ∧ b<c ∧ c<e:=by refine ⟨?_,?_,?_,?_⟩ <;> dsimp [a,b,c] <;>linarith only [he.1]
  obtain ⟨ha,hab,hbc,hce⟩:=hz
  have hc1:=hce.trans he.2
  let F(z:Patch):=chord (light (Basin.form z) t) a b c
  have hf:ContinuousOn F (cage q D Z):=by
    have ha':=contains (D:=D) (Z:=Z) hl hu ⟨ha,hab.trans (hbc.trans hc1)⟩ t
    have hb:=contains (D:=D) (Z:=Z) hl hu ⟨by linarith,hbc.trans hc1⟩ t
    have hc:=contains (D:=D) (Z:=Z) hl hu ⟨by linarith,hc1⟩ t
    have hd:=(((hc.sub ha').div_const (c-a)).sub ((hb.sub ha').div_const (b-a))).div_const (c-b)
    apply hd.congr
    intro y _
    unfold F chord
    rw [dd_eq hbc.ne',dd_eq (hab.trans hbc).ne',dd_eq hab.ne']
    rfl
  obtain ⟨s,hs⟩:=cage_compact.bddBelow_image hf
  refine ⟨|s|+1,by positivity,fun p hp hw l L n hL hh hn=>?_⟩
  have h₀:=hs (mem_image_of_mem F hp)
  change s≤chord (light p t) a b c at h₀
  exact lt_trans (by linarith only [h₀,neg_abs_le s]) (hw.boundChord ha hab hbc (hce.trans_le hL) hh hn)

end Chambers.Rock.Beacon
