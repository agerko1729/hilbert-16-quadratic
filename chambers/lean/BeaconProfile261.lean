import BeaconUniform261
import BeaconSoft261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
variable {L n M:ℝ}
def ticker (q:ℝ):= -q*(1+q)*(1/(1+2*q))^2
theorem ticker_pos (hl:-(1/2)<q) (hq:q<0):0<ticker q:=by
  have h₁:0<1+q:=by linarith
  have h₂:0<1+2*q:=by linarith
  unfold ticker
  exact mul_pos (mul_pos (neg_pos.mpr hq) h₁) (sq_pos_of_pos (one_div_pos.mpr h₂))
theorem ticker_eq (p:Params):ticker p.q= -p.q*(1+p.q)*p.t^2:=by simp [ticker,Params.t]
theorem ready (hl:-(1/2)<q) (hq:q<0) (hs:0<s):∀ᶠ A:ℝ in atTop,
    0< inn q A ∧ 0<out q A ∧ ray q A*out q A/inn q A <s:=by
  have hh:= (gone hq).eventually (Iio_mem_nhds (show (0:ℝ)<s/8 by linarith))
  filter_upwards [eventually_gt_atTop (6:ℝ),hh] with A ha hh
  have hA:0<A:=by linarith
  have h₁:A/4< inn q A:=by unfold inn;nlinarith only [ha,hl,mul_lt_mul_of_pos_left hl hA]
  have h₂:out q A<2*A:=by unfold out;nlinarith only [ha,hl,mul_lt_mul_of_pos_left hl hA]
  have h₃:0<out q A:=by unfold out;nlinarith only [ha,hq,mul_neg_of_pos_of_neg hA hq]
  have hi:0< inn q A:=by linarith
  change ray q A<s/8 at hh
  refine ⟨hi,h₃,(div_lt_iff₀ hi).mpr ?_⟩
  linarith only [mul_lt_mul_of_pos_right hh h₃,mul_lt_mul_of_pos_left h₁ hs,mul_lt_mul_of_pos_left h₂ hs]
theorem compose (hp:Range p) (hc:0<p.C) (hα:0≤p.α) (hβ:0≤p.β) (ht:0≤hinge p)
    (hs:6*(p.β*hinge p)<(ticker p.q*(p.A-1)-p.β*s)*(-p.q))
    (hl:0<l) (hL:0<L) (hn:L<n) (hu:Trend (shadeUp p.q s l) l L n):
    Trend (full p (hinge p+ray p.q l)) l L n:=by
  have hq:=hp.upper
  have hv:-(1/2)<p.q:=by linarith only [hp.lower]
  have hk:0<1+p.q:=by linarith
  have hj:0<1-p.q:=by linarith
  have ha:=hp.apos
  have hb:=ticker_pos hv hq
  let v:=ticker p.q*(p.A-1)-p.β*s
  have hv':0<v:=pos_of_mul_pos_left ((mul_nonneg (by norm_num) (mul_nonneg hβ ht)).trans_lt hs) (neg_nonneg.mpr hq.le)
  have hsoft:Trend (soft p.q v (p.β*hinge p)) l L n:=(soft_rise hv hq hv' (mul_nonneg hβ ht) hs).trend hl hL hn
  have h₀:Shape 1 (ray (1+p.q)):=ray_shape (by linarith) (by simpa using hk)
  have h₁:=h₀.rise.trend hl hL hn
  have h₂:Trend (down (p.q-1)) l L n:=(down_shape (by linarith)).rise.trend hl hL hn
  have h₃:Trend (active p.q p.A) l L n:=(active_shape ha hq hk).rise.trend hl hL hn
  have hr:=(((h₁.mix h₂ (mul_pos hj hc) (mul_pos hb ha).le).mix h₃ one_pos hα).mix hu one_pos hβ).mix hsoft one_pos zero_le_one
  convert hr using 1
  funext y
  dsimp only [full,plain,shadow,down,shadeUp,soft,v]
  rw [ticker_eq];ring
theorem limits (hl:-(1/2)<q) (hq:q<0) (hM:0<M): ∀ᶠ A:ℝ in atTop,
    0< inn q A ∧ 0<out q A ∧ ∀p:Params,p.q=q→p.A=A→0<p.C→0≤p.α→0≤p.β→p.β≤(A-1)*M→
      ∀l∈Ioc 0 A,∀ L≥A,∀ n>L,Trend (full p (hinge p+ray q l)) l L n:=by
  let s:=ticker q/(2*M)
  have hs:0<s:=div_pos (ticker_pos hl hq) (by positivity)
  have he:ticker q=2*M*s:=by unfold s;field_simp
  filter_upwards [ready hl hq (div_pos (mul_pos hs (neg_pos.mpr hq)) (by norm_num: (0:ℝ)<6)),
    under hl hq hs,eventually_gt_atTop (1:ℝ)] with A ht hu ha
  refine ⟨ht.1,ht.2.1,fun p e₁ e₂ h₁ h₂ h₃ h₄ l hl' L hL n hn=>?_⟩
  subst q
  subst A
  have hA:0<p.A:=by linarith
  have hT:0≤hinge p:=le_of_lt (div_pos (mul_pos (Real.rpow_pos_of_pos hA _) ht.2.1) ht.1)
  apply compose ⟨hA,by linarith only [hl],hq⟩ h₁ h₂ h₃ hT _ hl'.1 (hA.trans_le hL) hn (hu l hl' L hL n hn)
  have hi:hinge p<s*(-p.q)/6:=ht.2.2
  rw [he]
  linarith only [mul_lt_mul_of_pos_left hi (mul_pos (sub_pos.mpr ha) hM),
    mul_le_mul_of_nonneg_right h₄ hT,mul_le_mul_of_nonneg_right h₄ (mul_pos hs (neg_pos.mpr hq)).le]

end Chambers.Rock.Beacon
