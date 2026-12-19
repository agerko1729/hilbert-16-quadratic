import BeaconSign261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
open ChamberRight ChamberBranches ChamberLoopGeometry ChamberAscent
variable {Γ:Orbit} {c:Homoclinic p} {n M:ℝ}
private theorem diff {i o a : ℝ → ℝ} (ho : IntegrableOn o (Ioi 0)) (hi : IntegrableOn i (Ioi 0))
    (s t : ℝ) (hd : ∀ x, a x=s*o x-t*i x) :
    IntegrableOn a (Ioi 0) ∧ (∫ y in Ioi 0, a y) =
      s*(∫ y in Ioi 0, o y)-t*(∫ y in Ioi 0, i y) := by
  rw [funext hd]
  refine ⟨(ho.const_mul s).sub (hi.const_mul t),?_⟩
  rw [integral_sub (ho.const_mul s) (hi.const_mul t),integral_const_mul,integral_const_mul]

private theorem combine {i o : ℝ → ℝ} (hi : Measures q A i) (ho : Measures q A o) (s t : ℝ) :
    let w := combo o i s t
    Measures q A w ∧ total q w=s*total q o-t*total q i ∧
      mean q w=s*mean q o-t*mean q i ∧ residue q A w=s*residue q A o-t*residue q A i := by
  let w := combo o i s t
  obtain ⟨ha,he⟩ := diff (a:=mass q w) ho.plain hi.plain s t (by intro y; unfold mass w combo; ring)
  obtain ⟨hb,hf⟩ := diff (a:=ChamberLoopBarrier.first q w) ho.linear hi.linear s t (by intro y; unfold ChamberLoopBarrier.first mass w combo; ring)
  obtain ⟨hc,hg⟩ := diff (a:=pole (shift q) A w) ho.centered hi.centered s t (by intro y; unfold pole w combo; ring)
  exact ⟨⟨ha,hb,hc⟩,he,hf,hg⟩


theorem combined {i o:ℝ→ℝ} (hi:Sound q i) (ho:Sound q o) (s t:ℝ) {F:ℝ→ℝ} (hf:K F):
    IntegrableOn (blend q (combo o i s t) F) (Ioi 0) ∧
    load q (combo o i s t) F=s*load q o F-t*load q i F:=
  diff (ho _ hf) (hi _ hf) s t (by intro x;unfold blend mass combo;ring)
theorem smooth (b:Bundle p w l u h):ContinuousAt w p.A:=by
  have hz:p.A∈Ioo l u:=⟨b.sectionL,b.sectionU⟩
  rw [←b.same]
  exact (b.rise.motion _ hz).adjoint.continuousAt.sub (b.fall.motion _ hz).adjoint.continuousAt
def diffMass (d:Data Γ c):=combo d.loop d.orbit (total p.q d.orbit) (total p.q d.loop)
theorem compare (d:Data Γ c) (hp:Range p) (hθ:0≤p.θ) (ha:0<p.α)
    {P:ℝ→ℝ} (hr:ReturnAt p.field Γ P x) (hn:deriv P x=1)
    (he:mean p.q d.loop/total p.q d.loop=mean p.q d.orbit/total p.q d.orbit):
    Tone p (diffMass d) (p.A+d.n) ∧ ContinuousAt (diffMass d) p.A ∧
     variance p.q (diffMass d)=total p.q d.orbit*variance p.q d.loop-total p.q d.loop*variance p.q d.orbit:=by
  obtain ⟨hi,ho,h₀,h₁,_⟩:=ChamberNegativeRank.pair d hp.lower hp.upper hθ ha hr hn
  let s:=total p.q d.orbit
  let t:=total p.q d.loop
  obtain ⟨hm,hz,hv,hR⟩:=combine hi ho s t
  have hT:=d.ascent (τ:=t) h₀
  have hj:total p.q (combo d.loop d.orbit s t)=0:=by rw [hz];unfold s t;ring
  have hh:mean p.q (combo d.loop d.orbit s t)=0:=by
    rw [div_eq_div_iff h₁.ne' h₀.ne'] at he
    rw [hv];unfold s t;linarith only [he]
  have hs:=rank hm hp.lower hp.upper hT hj hh
  let i:=ChamberBranches.orbit d hr hn zero_lt_one
  let o:=negative_loop d hp.lower hp.upper hθ ha hr hn zero_lt_one
  have hA:Sound p.q d.orbit:=by simpa only [one_mul] using sound i hp
  have hB:Sound p.q d.loop:=by simpa only [one_mul] using sound o hp
  have hc:ContinuousAt d.loop p.A:=by simpa only [one_mul] using smooth o
  have hd:ContinuousAt d.orbit p.A:=by simpa only [one_mul] using smooth i
  refine ⟨⟨hp,fun _ hf=>(combined hA hB s t hf).1,hj,hh,hs,?_,hT⟩,(continuousAt_const.mul hc).sub (continuousAt_const.mul hd),
    (combined hA hB s t (by intro y hy;fun_prop)).2⟩
  intro T
  have he:=T.vanishes hp i
  have hf:=T.vanishes hp o
  simp only [one_mul] at he hf
  change load _ (combo d.loop d.orbit s t) _+_ * residue _ _ (combo d.loop d.orbit s t)=0
  rw [(combined hA hB s t T.cont).2,hR]
  linear_combination s*hf -t*he
theorem separation (hl:-(1/2)<q) (hq:q<0) (hM:0<M):∀ᶠ A:ℝ in atTop,
    ∀(p:Params),p.q=q→p.A=A→0<p.C→0<p.α→0≤p.θ→0≤p.β→p.β≤(A-1)*M→
    ∀{c:Homoclinic p} {Γ:Orbit} {P:ℝ→ℝ} {x:ℝ} (d:Data Γ c),
      ReturnAt p.field Γ P x→deriv P x=1→
      mean p.q d.loop/total p.q d.loop=mean p.q d.orbit/total p.q d.orbit→
      variance p.q d.loop/total p.q d.loop<variance p.q d.orbit/total p.q d.orbit:=by
  filter_upwards [signs hl hq hM] with A h p he he' hc ha hθ hb hB c Γ P x d hr hn hm
  have hp:Range p:=⟨d.hp.1,by rw [he];linarith only [hl],he.symm ▸ hq⟩
  obtain ⟨ht,hd,hv⟩:=compare d hp hθ ha hr hn hm
  have hg:=h p _ _ he he' hc ha.le hb hB ht hd
  obtain ⟨_,_,h₀,h₁,_⟩:=ChamberNegativeRank.pair d hp.lower hp.upper hθ ha hr hn
  rw [div_lt_div_iff₀ h₁ h₀]
  linarith only [hg,hv]

end Chambers.Rock.Beacon
