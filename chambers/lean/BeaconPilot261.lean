import BeaconInspect261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
open Ascend Ascend.Basin
open ChamberLoopGeometry (Data)
open ChamberRight (Homoclinic)
open ChamberNegativeAction (result)
variable {w i o:ℝ→ℝ} {Γ:Orbit} {c:Homoclinic p} {P:ℝ→ℝ} {b D Z n:ℝ}
theorem residual (hi:Measures q A i) (ho:Measures q A o) (s t:ℝ):
    residue q A (ChamberAscent.combo o i s t)=s*residue q A o-t*residue q A i:=by
  unfold residue
  rw [show pole (shift q) A (ChamberAscent.combo o i s t)=fun y=>s*pole (shift q) A o y-t*pole (shift q) A i y by
    funext x;unfold pole ChamberAscent.combo;ring]
  rw [integral_sub (ho.centered.const_mul s) (hi.centered.const_mul t),integral_const_mul,integral_const_mul]

theorem ratio (d:Data Γ c) (hp:Range p) (hθ:0≤p.θ) (ha:0<p.α)
    (hr:ReturnAt p.field Γ P x) (hn:deriv P x=1) (hm:axis p d.loop=axis p d.orbit)
    (hv:(1+p.A)*p.α*residue p.q p.A (diffMass d)<b*variance p.q (diffMass d)):
    wind p d.orbit 1 b<wind p d.loop 1 b:=by
  obtain ⟨hi,ho,h₀,h₁,_⟩:=ChamberNegativeRank.pair d hp.lower hp.upper hθ ha hr hn
  obtain ⟨_,_,hs⟩:=compare d hp hθ ha hr hn hm
  have hc:ChamberNegativeAction.cost p*p.A=(1+p.A)*p.α:=by
    have ht:=hp.apos;unfold ChamberNegativeAction.cost Params.α;field_simp
  rw [hs,diffMass,residual hi ho] at hv
  unfold wind result response
  rw [hc,div_lt_div_iff₀ h₀ h₁]
  linarith only [hv]

theorem Tone.pilot (a:Tone p w n) (hz:ContinuousAt w p.A) (hA:4≤p.A) (ha:0<p.α) (hb:0<p.β)
    (ht:p.β<t/32) (he:e<p.A) (hh:∀y∈Ioc 0 e,w y=0) (hF:Rise (light p t))
    (hs:∀l L n:ℝ,e≤l→l<L→L<n→ -D<chord (light p t) l L n)
    (hd:p.β*D≤(-b)*t/64):
    (1+p.A)*p.α*residue p.q p.A w<b*variance p.q w:=by
  obtain ⟨l,L,hl,hw,hL,hk⟩:=a.cut he hh
  let r:=chord (light p t) l L n
  obtain ⟨hr,hp⟩:=a.margin hz (fun _ hy=>(hF.1 _ hy).continuousAt) hw hL hk
    (hF.trend hw.lpos (a.hp.apos.trans hw.AL) hL)
  have hu:=hs _ _ _ hl (hw.lA.trans hw.AL) hL
  have hv:=a.energy hA ha hb ht
  have hT:0<t/64:=by linarith only [hb,ht]
  have hm:=mul_pos (mul_pos (add_pos zero_lt_one a.hp.apos) ha) a.r
  have hq:t/64*((1+p.A)*p.α*residue p.q p.A w)<(p.β*r)*variance p.q w:=by
    unfold r;linarith only [hv,mul_lt_mul_of_pos_left hp hb]
  have h₀:variance p.q w<0:=neg_of_mul_pos_right ((mul_pos hT hm).trans hq) (mul_neg_of_pos_of_neg hb hr).le
  have h₁:b*(t/64)≤p.β*r:=by unfold r;linarith only [hd,mul_lt_mul_of_pos_left hu hb]
  apply (mul_lt_mul_iff_right₀ hT).mp
  linarith only [hq,mul_le_mul_of_nonpos_right h₁ h₀.le]

theorem exactWind (hl:-(1/2)<q) (hq:q<0) (hD:0<D):∃ δ> (0:ℝ),∃ N> (0:ℝ),∀ (p:Params),
    p.q=q→p.A≤D→Area p→0<p.α→p.θ<δ→∀ b:ℝ,b≤-N*p.θ→
    ∀ {Γ:Orbit} {c:Homoclinic p} {P:ℝ→ℝ} {x:ℝ} (d:Data Γ c),
       ReturnAt p.field Γ P x→deriv P x=1→axis p d.loop=axis p d.orbit→wind p d.orbit 1 b<wind p d.loop 1 b:=by
  obtain ⟨t,ht,s,hs,hs',hf⟩:=breeze hl hq
  obtain ⟨e,he,hh⟩:=floor hl hq D 1
  obtain ⟨B,hB,hc⟩:=chordBound hl hq he D 1 t
  have hR:=rate_pos hq hD
  let N:=64*(rate q D*B)/t
  refine ⟨min 1 (s/rate q D),lt_min zero_lt_one (div_pos hs hR),N,by unfold N;positivity,?_⟩
  intro p hq' ha h hα hθ b hb Γ c P x d hr hn hm
  subst q
  have hp:Range p:=⟨h.pos,by linarith [hl],hq⟩
  have hv:=four h hq
  rw [lt_min_iff,lt_div_iff₀ hR] at hθ
  have hy:=cage_in h hq ha hθ.1.le
  have hβ:=h.theta.trans h.back
  have hw: p.β≤rate p.q D*p.θ:=(le_add_of_nonneg_right hα.le).trans (scale h hq ha)
  have hz:p.β<s:=by linarith only [hw,hθ.2]
  have hF:=hf p rfl hv.le (positiveC h hq) hα.le hβ.le hz
  have hid:N*t=64*(rate p.q D*B):=div_mul_cancel₀ _ ht.ne'
  have hu:p.β*B≤(-b)*t/64:=by
    linarith only [mul_le_mul_of_nonneg_right hb ht.le,congrArg (· * p.θ) hid,mul_le_mul_of_nonneg_right hw hB.le]
  obtain ⟨hT,hC,_⟩:=compare d hp h.theta.le hα hr hn hm
  apply ratio d hp h.theta.le hα hr hn hm
  exact hT.pilot hC hv.le hα hβ (hz.trans_le hs') (by linarith only [he.2,hv])
    (start d hp h.theta.le hα hr hn (hh p hy)) hF (hc p hy hF) hu

end Chambers.Rock.Beacon
