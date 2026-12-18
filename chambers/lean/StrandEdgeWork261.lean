import StrandEdgeGrade261

/-! Integrate the two estimates along actual
    trajectories up to their horizontal turn. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
open Wire
variable {m:Plane} {j b t:ℝ}
theorem compensate (s:Rail v m j b) (hq:0<(decode v).q) (P:ℝ→ℝ) {I:Set ℝ}
    (hc:Convex ℝ I) (ht:I⊆Iic 0)
    (hf:∀ t∈I,∃ a,HasDerivAt P a (s.y t) ∧ grad s t≤a):
    MonotoneOn (fun t=>run s t-P (s.y t)) I:=by
  have hd (t:ℝ) (hi:t∈I):∃ a, HasDerivAt (fun t=>run s t-P (s.y t)) a t ∧ 0≤a:=by
    obtain ⟨a,ha,hA⟩:=hf t hi
    refine ⟨_,(run_rate s hq (ht hi)).fun_sub (ha.comp t (ordinate s (ht hi))),?_⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonpos_right hA (drops s (ht hi)))
  apply monotoneOn_of_deriv_nonneg hc
  · exact fun t hi=>(hd t hi).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun t hi=>(hd t (interior_subset hi)).choose_spec.1.differentiableAt.differentiableWithinAt
  intro t hi
  obtain ⟨a,ha,hh⟩:=hd t (interior_subset hi)
  rwa [ha.deriv]

theorem gain (s:Rail v m j b) (hq:0<(decode v).q) {a:ℝ} (hy:s.y a≤(decode v).A):MonotoneOn (run s) (Icc a 0):=by
  have hh:=compensate s hq (fun _=>0) (convex_Icc a 0) Icc_subset_Iic_self (fun t ht=>
    ⟨0,hasDerivAt_const _ _, Stock.lower s ht.2 ((s.anti.antitoneOn (ht.1.trans ht.2) ht.2 ht.1).trans hy)⟩)
  simpa only [sub_zero] using hh

namespace Stock
variable (h:Stock (decode v) B d u r N T Y) (hw:Well (decode v)) (hc:Crest v m)
include h hw hc
theorem loss (s:Rail v m j b) (ht:t≤0) (hy:(decode v).A≤s.y t):
    -j*energy (decode v) b m - B*toll N d T/2 ≤ run s t:=by
  let H(x:ℝ):=16*M N d*B*T*x^(1-2*d)
  have hd (x:ℝ) (hx:0<x): HasDerivAt H (16*M N d*B*T*(1-2*d)*x^(-2*d)) x:=by
    have he:=(Real.hasDerivAt_rpow_const (p:=1-2*d) (.inl hx.ne')).const_mul (16*M N d*B*T)
    rwa [show 1-2*d-1= -2*d by ring,←mul_assoc] at he
  have ho:=compensate s h.qp H (convex_Iic t) (Iic_subset_Iic.mpr ht) (fun x hx=>
    ⟨_,hd _ (s.pos.trans_le (above s (hx.trans ht))),
    h.upper hw hc s (hx.trans ht) (hy.trans (s.anti.antitoneOn (hx.trans ht) ht hx))⟩)
  have he:Tendsto (fun t=>run s t-H (s.y t)) atBot (𝓝 (-j*energy (decode v) b m-H m.2)):=
    (tendsto_const_nhds.mul ((regular s.pos (s.small.trans s.top).le).tendsto.comp s.limit)).sub
      ((hd _ (hc.pos hw)).continuousAt.tendsto.comp s.limit.snd_nhds)
  have hh: -j*energy (decode v) b m-H m.2 ≤ run s t-H (s.y t):=le_of_tendsto he
    ((eventually_le_atBot t).mono (fun x hx=>ho hx (show t≤t from le_rfl) hx))
  have hm:=zero_lt_one.trans h.rules.heavy
  have hb:=h.factor
  have hT:=h.Tp
  have hy:=s.pos.trans_le (above s ht)
  have hf:0≤H (s.y t):=by unfold H;positivity
  have hg:H m.2 ≤ B*toll N d T/2:=by
    have hi:=Real.rpow_le_rpow (hc.pos hw).le (h.cap (hc.pos hw) (hc.root hw)) (show 0≤1-2*d by linarith only [h.index.1,h.qu])
    unfold H toll
    linarith only [mul_le_mul_of_nonneg_left hi (show 0≤16*M N d*B*T by positivity)]
  linarith only [hh,hf,hg]

theorem profit (s:Rail v m (-1) b) {a:ℝ} (ha:a≤0) (hy:s.y a=(decode v).A):
    run s a+B*bounty r d T Y≤run s 0:=by
  have h₁:Y<2*Y:=lt_two_mul_self h.rules.low
  have h₂:2*Y<(decode v).A:=by linarith only [h.rules.small,h.big]
  obtain ⟨e,he,hE⟩:=s.crosses le_rfl (s.initial.trans_lt (h.shallow hw hc s)) (h₁.trans (h₂.trans s.top))
  obtain ⟨c,hc',hC⟩:=s.crosses he.le (hE.trans_lt h₁) (h₂.trans s.top)
  have hc₀:=hc'.le.trans he.le
  have hac:a≤c:=le_of_not_gt (fun hh=>(hy.trans_gt (hC.trans_lt h₂)).not_gt (s.anti hc₀ ha hh))
  let U:=B*bounty r d T Y/Y
  have ho:=compensate s h.qp (fun x=> -U*x) (convex_Icc c e) (fun x hx=>hx.2.trans he.le) (fun t ht=>
    ⟨-U,hasDerivAt_const_mul _,le_neg.mp (h.cost hw hc s (ht.2.trans he.le)
      (hE.symm.trans_le (s.anti.antitoneOn (ht.2.trans he.le) he.le ht.2))
      ((s.anti.antitoneOn hc₀ (ht.2.trans he.le) ht.1).trans_eq hC))⟩)
  have hk:=ho ⟨le_rfl,hc'.le⟩ ⟨hc'.le,le_rfl⟩ hc'.le
  dsimp only at hk
  rw [hC,hE] at hk
  have hh:=gain s h.qp hy.le
  have hi:=hh ⟨le_rfl,ha⟩ ⟨hac,hc₀⟩ hac
  have hj:=hh ⟨hac.trans hc'.le,he.le⟩ ⟨ha,le_rfl⟩ he.le
  have hu:U*Y=B*bounty r d T Y:=div_mul_cancel₀ _ h.rules.low.ne'
  linarith only [hk,hi,hj,hu]
end Stock
end Edge
end Chambers.Sct.Jump.Fade
