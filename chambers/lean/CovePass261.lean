import CoveStrip261

/-! Each half of an actual upper loop crosses the
    zero of the mechanical ordinate exactly once. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane} (c:Link b) (h:Chart b) {j:ℝ}
include h
theorem central:height c 0<0:=by
  have hp:(c.z 0).2<A b:=by rw [c.turn];exact sub_lt_self _ c.bottom
  have h₁:(c.z 0).1+T b<0:=by
    rw [c.turn,Params.xNull_eq]
    change -A b*T b/(A b-c.M)+T b<0
    rw [←lt_sub_iff_add_lt,div_lt_iff₀ (sub_pos.mpr (show c.M<A b from c.positive))]
    linarith only [mul_pos h.1.tp c.bottom]
  have h₂:coordY b (c.z 0)<0:=div_neg_of_neg_of_pos
    (add_neg (div_neg_of_neg_of_pos h₁ h.wp) (mul_neg_of_pos_of_neg h.rp (div_neg_of_neg_of_pos (sub_neg.mpr hp) h.pp))) h.1.scale
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.ap h₂) (sub_pos.mpr (xsmall c h 0))
theorem crossing (hj:j^2=1) (t:ℝ) (ht:0<t) (hz:height c (j*t)=0):0<j*deriv (height c) (j*t):=by
  let m:=c.z (j*t)
  have hx:=xsmall c h (j*t)
  have he:coordY b m=0:=by
    have hu:=h.aux hx
    change Z b m=0 at hz
    rw [hz,zero_mul] at hu
    exact (mul_eq_zero.mp hu.symm).resolve_left h.ap.ne'
  have hp:0<j*((plan b).field.eval m).2:=c.advance j t hj ht
  rw [←h.reconstruct m,h.eval,he] at hp
  simp only [w,runX,runY,mul_zero,zero_mul,neg_zero,zero_pow (by norm_num:2≠0),zero_add,add_zero] at hp
  have hg:0<j*coordX b m:=by
    apply pos_of_mul_pos_right _ (mul_pos (mul_pos (mul_pos h.wp h.pp) h.rp) (sub_pos.mpr hx)).le
    linarith only [hp]
  have hd:0<1-coordX b m:=sub_pos.mpr hx
  have hr:0<j*left b m:=by
    unfold left ChamberAffineMotion.X
    change Z b m=0 at hz
    rw [hz]
    simp only [ChamberAffineSmall.P,zero_pow (by norm_num:2≠0),zero_mul,zero_div,add_zero]
    unfold G
    rw [show j*(K b/(1-coordX b m)-K b)=K b*(j*coordX b m)/(1-coordX b m) by field_simp;ring]
    exact div_pos (mul_pos h.kp hg) hd
  rw [(rates c h _).1.deriv,mul_left_comm j]
  exact mul_pos (positive_scale c h _) hr
theorem one (hj:j^2=1):∃ t>0,height c (j*t)=0 ∧
    (∀ s,0≤s → s<t → height c (j*s)<0) ∧ (∀ s,t<s → 0<height c (j*s)):=by
  let H:=fun t:ℝ=>height c (j*t)
  have hd(t:ℝ):HasDerivAt H (j*deriv (height c) (j*t)) t:=by
    have hh:HasDerivAt (height c) (deriv (height c) (j*t)) (j*t):=(rates c h _).1.differentiableAt.hasDerivAt
    exact (hh.comp t ((hasDerivAt_id' t).const_mul j)).congr_deriv (by ring)
  have hl:Tendsto H atTop (𝓝 1):=by
    rcases sq_eq_one_iff.mp hj with rfl|rfl
    · simpa only [H,one_mul] using (ends c h (later c)).1
    simpa only [H,comp_def,neg_one_mul] using ((ends c h (earlier c)).1.comp tendsto_neg_atTop_atBot)
  have hc:Continuous H:=continuous_iff_continuousAt.mpr fun t=>(hd t).continuousAt
  have h₀:H 0<0:=by simpa [H] using central c h
  obtain ⟨u,hu,hp⟩:=((eventually_gt_atTop 0).and (hl.eventually_const_lt zero_lt_one)).exists
  obtain ⟨t,ht,hz⟩:=intermediate_value_Ioo hu.le hc.continuousOn ⟨h₀,hp⟩
  have he {s t:ℝ} (hs:0≤s) (hst:s<t) (hp:0≤H s):0<H t:=by
    apply Excursion.upcross hst (fun t _=>(hd t).differentiableAt) _ hp
    intro w hw he
    have hy:0<w:=(hs.trans hw.1).lt_of_ne (fun hh=>h₀.ne (hh.symm ▸ he))
    rw [(hd w).deriv]
    exact crossing c h hj w hy he
  exact ⟨t,ht.1,hz,fun _ hs hs'=>lt_of_not_ge fun hh=>(he hs hs' hh).ne' hz,
    fun _ hs=>he ht.1.le hs hz.ge⟩
structure Turns (l r:ℝ):Prop where
  start:l<0
  stop:0<r
  first:height c l=0
  last:height c r=0
  inside:∀ t∈Ioo l r,height c t<0
  ahead:∀ t<l,0<height c t
  after:∀ t,r<t → 0<height c t
theorem two:∃ l r,Turns c l r:=by
  obtain ⟨l,hl,he,hi,ho⟩:=one c h (j:= -1) (by norm_num)
  obtain ⟨r,hr,he',hi',ho'⟩:=one c h (j:=1) (by norm_num)
  simp only [one_mul,neg_one_mul] at he hi ho he' hi' ho'
  refine ⟨-l,r,neg_neg_of_pos hl,hr,he,he',?_,?_,ho'⟩
  · intro t ht
    rcases le_total 0 t with hp|hp
    · exact hi' t hp ht.2
    simpa using hi (-t) (neg_nonneg.mpr hp) (by linarith only [ht.1])
  intro t ht
  simpa using ho (-t) (by linarith only [ht])
end Chambers.Sct.Jump.Shoal.Cove
