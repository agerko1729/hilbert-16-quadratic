import BeaconProfile261
import BeaconTone261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
variable {L n M:ℝ} {F k:ℝ→ℝ}
def variance (q:ℝ) (w:ℝ→ℝ):=load q w (fun y=>y^2)
namespace Tone
variable (b:Tone p w n)
include b
theorem low:∃ l L,Switches p.A l L w ∧ L<n ∧ ∀y∈Ioc L n,0≤w y:=by
  rcases b.pat.low with ⟨hh,a,x,ha,hx,he,h₀⟩|hh
  · let f:=fun y:ℝ=>(-1)*y+n
    have hr:load p.q w f=0:=b.line _ _
    have hv:0<load p.q w f:=by
      apply ChamberAscent.pos_integral (b.sound _ (by intro t ht;unfold f;fun_prop)) _ ha hx
      · intro y hy
        exact mul_pos (mul_pos (rpos (ha.trans_lt hy.1)) (h₀ y hy)) (by unfold f;linarith only [hy.2,he])
      intro y hy
      rcases le_or_gt y n with hu|hu
      · exact mul_nonneg (mul_nonneg (rpos hy).le (hh _ ⟨hy,hu⟩)) (by unfold f;linarith)
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (rpos hy).le (b.pat.hi _ hu)) (by unfold f;linarith)
    exact (hv.ne' hr).elim
  exact hh
theorem judge (hc:ContinuousAt w p.A) (hk:K F) (hl:Switches p.A l L w)
    (hn:L<n) (hp:∀y∈Ioc L n,0≤w y) (ht:Trend F l L n) (hv:0≤load p.q w F):
    variance p.q w<0:=by
  obtain ⟨k,s,he,hk'⟩:=ht
  let D:=fun y:ℝ=>F l+(y-l)*(k L+s*(y-L))-F y
  have id (y:ℝ) (hy:0<y):D y=(y-l)*(k L+s*(y-L)-k y):=by dsimp [D];rw [he y hy];ring
  have hd:K D:=by intro y hy;unfold D;have :=hk y hy;fun_prop
  have hj:0<load p.q w D:=by
    have hr:ContinuousAt (blend p.q w D) p.A:=((dr b.hp.apos).continuousAt.mul hc).mul (hd _ b.hp.apos)
    have hs:0<blend p.q w D p.A:=by
      unfold blend mass
      rw [id _ b.hp.apos]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (rpos b.hp.apos) hl.low)
        (mul_neg_of_pos_of_neg (sub_pos.mpr hl.lA) (sub_neg.mpr (hk'.left _ ⟨b.hp.apos,hl.AL⟩)))
    obtain ⟨u,v,hu,hh⟩:=mem_nhds_iff_exists_Ioo_subset.mp (hr.eventually_const_lt hs)
    apply ChamberAscent.pos_integral (b.sound _ hd) _ b.hp.apos.le hu.2 (fun y hy=>hh ⟨hu.1.trans hy.1,hy.2⟩)
    intro y hy
    unfold blend mass
    rw [id y hy,mul_assoc]
    refine mul_nonneg (rpos hy).le ?_
    rcases le_or_gt y l with ha|ha
    · have ha':=hk'.left _ ⟨hy,(ha.trans_lt hl.lA).trans hl.AL⟩
      exact mul_nonneg (hl.start _ ⟨hy,ha⟩) (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr ha'.le))
    rcases lt_trichotomy y L with hu|rfl|hu
    · exact mul_nonneg_of_nonpos_of_nonpos (hl.box _ ⟨ha.le,hu.le⟩).2
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le) (sub_nonpos.mpr (hk'.left _ ⟨hy,hu⟩).le))
    · simp
    rcases lt_trichotomy y n with hu'|rfl|hu'
    · exact mul_nonneg (hp _ ⟨hu,hu'.le⟩) (mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr (hk'.mid _ ⟨hu,hu'⟩).le))
    · simp [hk'.endAt]
    exact mul_nonneg_of_nonpos_of_nonpos (b.pat.hi _ hu')
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le) (sub_nonpos.mpr (hk'.right _ hu').le))
  have hz:load p.q w D+load p.q w F=s*variance p.q w:=by
    rw [←b.sound.add hd hk]
    let x:=k L-s*(l+L)
    let y:=F l-k L*l+s*l*L
    rw [show (fun z=>D z+F z)=(fun z=>s*z^2+(x*z+y)) by funext z;unfold D x y;ring,
      b.sound.add (v:=fun z=>s*z^2) (k:=fun z=>x*z+y) (by intro z h;fun_prop) (by intro z h;fun_prop),
      b.line,add_zero,Sound.mul (v:=fun z=>z^2)]
    rfl
  exact neg_of_mul_pos_right (hz ▸ add_pos_of_pos_of_nonneg hj hv) hk'.tilt.le
end Tone
theorem signs (hl:-(1/2)<q) (hq:q<0) (hM:0<M):∀ᶠ A:ℝ in atTop,
    ∀(p:Params) (w:ℝ→ℝ) (n:ℝ),p.q=q→p.A=A→0<p.C→0≤p.α→0≤p.β→p.β≤(A-1)*M→
    Tone p w n→ContinuousAt w p.A→variance p.q w<0:=by
  filter_upwards [limits hl hq hM] with A ha p w n hv ht h₁ h₂ h₃ h₄ b hc
  subst q
  subst A
  obtain ⟨l,L,hl,hn,hp⟩:=b.low
  have hz:=ha.2.2 p rfl rfl h₁ h₂ h₃ h₄ l ⟨hl.lpos,hl.lA.le⟩ L hl.AL.le n hn
  exact b.judge hc (reg_full p _) hl hn hp hz (b.total ha.2.1 ha.1 h₂ (le_add_of_nonneg_right (Real.rpow_nonneg hl.lpos.le _)))

end Chambers.Rock.Beacon
