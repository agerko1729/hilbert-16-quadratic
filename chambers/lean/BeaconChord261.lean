import BeaconSign261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
variable {L n M:ℝ} {F k:ℝ→ℝ}
def chord (w:ℝ→ℝ) (l L n:ℝ):=dd (dd w l) L n
theorem rotateChord (h₁:x≠s) (h₂:x≠t) (h₃:s≠t):chord w x s t=chord w s t x:=by
  unfold chord
  rw [dd_eq h₃.symm,dd_eq h₂.symm,dd_eq h₁.symm,dd_eq h₂,dd_eq h₁,dd_eq h₃.symm]
  field_simp;ring
theorem Rise.grow (hw:Rise w) (hs:0<s) (ht:0<t):StrictMonoOn (chord w s t) (Ioi 0):=by
  let h:=hw.incline hs
  have hd:∀y>0,0<deriv (chord w s t) y:=by
    intro y hy
    have hz:=inherit_sign (s:=1) h.fit 1 ht hy (fun z hz=>by simpa only [one_mul,step] using h.dd z hz)
    change 0<deriv (dd (dd w s) t) y
    simpa only [one_mul,step] using hz
  intro x hx y _ hxy
  obtain ⟨u,hu,he⟩:=(show Form (chord w s t) from h.fit.dd t).slope hx hxy
  linarith only [he,mul_pos (hd u (hx.trans hu.1)) (sub_pos.mpr hxy)]

theorem Rise.boundChord (hw:Rise w) (hx:0<x) (h₁:x<s) (h₂:s<t) (h₃:t<l) (h₄:l<L) (h₅:L<n):
    chord w x s t<chord w l L n:=by
  have hs:=hx.trans h₁
  have ht:=hs.trans h₂
  have hl:=ht.trans h₃
  have hL:=hl.trans h₄
  have hn:=hL.trans h₅
  calc
    _=chord w s t x:=rotateChord h₁.ne (h₁.trans h₂).ne h₂.ne
    _<chord w s t l:=hw.grow hs ht hx hl (by linarith)
    _=chord w t l s:=rotateChord h₂.ne (h₂.trans h₃).ne h₃.ne
    _<chord w t l L:=hw.grow ht hl hs hL (by linarith)
    _=chord w l L t:=rotateChord h₃.ne (h₃.trans h₄).ne h₄.ne
    _<chord w l L n:=hw.grow hl hL ht hn (by linarith)

namespace Tone
variable (b:Tone p w n)
include b
theorem margin (hc:ContinuousAt w p.A) (hk:K F) (hl:Switches p.A l L w)
    (hn:L<n) (hp:∀y∈Ioc L n,0≤w y) (ht:Trend F l L n):
    chord F l L n<0 ∧ load p.q w F<chord F l L n*variance p.q w:=by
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
  have hh:l<L:=hl.lA.trans hl.AL
  have hf (z:ℝ) (h₁:l<z):k z=dd F l z:=
    mul_left_cancel₀ (sub_pos.mpr h₁).ne' (by linarith only [he z (hl.lpos.trans h₁),identity F l z])
  have h₀:chord F l L n=s:=by
    unfold chord
    rw [dd_eq hn.ne',←hf _ hh,←hf _ (hh.trans hn),hk'.endAt]
    field_simp;ring
  rw [h₀]
  exact ⟨hk'.tilt,by linarith only [hj,hz]⟩
end Tone
end Chambers.Rock.Beacon
