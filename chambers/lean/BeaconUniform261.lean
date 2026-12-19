import BeaconSlope261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
variable {z L n:ℝ}
theorem large_l (hv:-(1/2)<q) (hq:q<0) (hs:0<s) (hl:6<l) (hu:l≤A)
    (he:8*(2+s)*ray q (l/2)<ray q 6*s) (hy:y∈Ioc 0 6):2*lift q s l (A/2)≤lift q s l y:=by
  have hp:0<l:=by linarith
  have ha:0<A/2:=by linarith
  have hh:0<l/2:=by linarith
  have ht:=curve_down hq hp
  have hd:dd (down q) l (A/2) ≤ dd (down q) l (l/2):=(ht.1.falls le_rfl).antitoneOn hh ha (by linarith)
  have hr:0<ray q l:=Real.rpow_pos_of_pos hp _
  have hj:=identity (down q) l (l/2)
  have hk:=identity (down q) l 6
  change _= -ray q (l/2) - -ray q l at hj
  change _= -ray q 6 - -ray q l at hk
  have ho:ray q l≤ray q (l/2):=by nlinarith only [hj,mul_pos hp (ht.2 _ hh)]
  have h₁:l*(dd (down q) l (A/2)) ≤ 2*ray q (l/2):=by nlinarith only [hj,hr,mul_le_mul_of_nonneg_left hd hp.le]
  have h₂:l*(ray q l/(A/2))≤2*ray q (l/2):=by
    rw [←mul_div_assoc,div_le_iff₀ ha]
    linarith only [mul_le_mul hu ho hr.le (hp.trans_le hu).le]
  have h₃:l*dd (down q) l 6≥ray q 6-ray q (l/2):=by linarith only [ho,hk,ht.2 6 (by norm_num)]
  have h₄:=mul_le_mul_of_nonneg_left (lift_high (s:=s) hv hq hp ha) hp.le
  have h₅:=mul_le_mul_of_nonneg_left (lift_low hq hp hs hy).2 hp.le
  have h₆:=mul_le_mul_of_nonneg_right h₁ (show 0≤1+s by linarith)
  have h₇:=mul_le_mul_of_nonneg_right h₃ hs.le
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [h₂,h₄,h₅,h₆,h₇,he,ho,hr,mul_pos hs (hr.trans_le ho)]
theorem small_l (hv:-(1/2)<q) (hq:q<0) (hs:0<s) (hl:0<l) (hu:l≤L) (ha:4*L<A)
    (he:56*(2+s)*(1+L)<A*(-q)) (hy:y∈Ioc 0 6):2*lift q s l (A/2)≤lift q s l y:=by
  have hp:0<A:=by linarith
  have hh:0<A/2:=by linarith
  have ht:=curve_down hq hl
  have hr:0<ray q l:=Real.rpow_pos_of_pos hl _
  have hj:=identity (down q) l (A/2)
  change _= -ray q (A/2) - -ray q l at hj
  have h₁:A*dd (down q) l (A/2)≤4*ray q l:=by
    nlinarith only [hj,show 0<ray q (A/2) from Real.rpow_pos_of_pos hh _,
      mul_pos (show 0<A-4*l by linarith) (ht.2 _ hh)]
  have h₂:A*(ray q l/(A/2))=2*ray q l:=by field_simp
  have h₃:8*(2+s)*ray q l < A*(carry q l/7):=by
    unfold carry bank
    have he':56*(2+s)*(1+l)<A*(-q):=by
      linarith only [he,mul_le_mul_of_nonneg_left hu (show 0≤2+s by linarith)]
    field_simp
    nlinarith only [he']
  have h₄:=mul_le_mul_of_nonneg_left (lift_high (s:=s) hv hq hl hh) hp.le
  have h₅:=mul_le_mul_of_nonneg_left (lift_low hq hl hs hy).1 hp.le
  have h₆:=mul_le_mul_of_nonneg_right h₁ (show 0≤1+s by linarith)
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [h₂,h₃,h₄,h₅,h₆,hr]
theorem gone (hq:q<0):Tendsto (ray q) atTop (𝓝 0):=by
  unfold ray
  simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hq)
theorem under (hv:-(1/2)<q) (hq:q<0) (hs:0<s):
    ∀ᶠ A:ℝ in atTop,∀ l∈Ioc 0 A,∀ L≥A,∀ n>L,Trend (shadeUp q s l) l L n:=by
  have hb:Tendsto (fun l:ℝ=>l/2) atTop atTop:=by
    refine tendsto_atTop.mpr fun t=>?_
    filter_upwards [eventually_ge_atTop (2*t)] with x hx;linarith
  have he:Tendsto (fun l:ℝ=>8*(2+s)*ray q (l/2)) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,mul_zero] using ((gone hq).comp hb).const_mul (8*(2+s))
  obtain ⟨z,hz⟩:=eventually_atTop.mp ((eventually_gt_atTop (6:ℝ)).and (he.eventually (Iio_mem_nhds
    (show 0<ray q 6*s from mul_pos (Real.rpow_pos_of_pos (by norm_num) q) hs))))
  filter_upwards [eventually_gt_atTop (4*z),eventually_gt_atTop (56*(2+s)*(1+z)/(-q)),
    eventually_gt_atTop (12:ℝ)] with A ha hh ht l hl L hL n hn
  have hd:=lift_curve hv hq hs hl.1
  have hR:6<L:=by linarith
  obtain ⟨b,hb⟩:=hd.1.draw (by norm_num) hR hn
  refine ⟨_,_,fun y hy=>lift_id hl.1 hy, hb.extend (A:=A) (by linarith) (by linarith) hL (hd.2 _ hR) ?_⟩
  intro y hy
  rcases le_total l z with hu|hu
  · exact small_l hv hq hs hl.1 hu ha ((div_lt_iff₀ (neg_pos.mpr hq)).mp hh) hy
  exact large_l hv hq hs (hz l hu).1 hl.2 (hz l hu).2 hy

end Chambers.Rock.Beacon
