import ZephyrSpireRange261

/-! Decreasing the displacement in a prescribed parameter direction opens
a fold or a cubic contact, uniformly over nearby stationary zeros with
nonpositive displacement to their left. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Tidepool
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:E×ℝ→ℝ}
  {w d: E} {x y r s t a b c:ℝ} {f:ℝ→ℝ}
open Spire
theorem no_neutral (ha:AnalyticAt ℝ F (w,x)) (hx:0<x) (hd:fderiv ℝ F (w,x) (d,0)<0)
    (hh:deriv (deriv (fun r=>F (w,r))) x<0 ∨ 0<deriv (deriv (deriv (fun r=>F (w,r)))) x):
    ∀ᶠz:E×ℝ×E×ℝ×ℝ in 𝓝 (w,x,d,0,x),0<z.2.2.2.1→F (z.1,z.2.1)=0→deriv (fun r=>F (z.1,r)) z.2.1=0→
      (∀y∈Ioo 0 z.2.1,F (z.1,y)≤0)→¬(F (z.1+z.2.2.2.1 • z.2.2.1,z.2.2.2.2)=0 ∧
        deriv (fun r=>F (z.1+z.2.2.2.1 • z.2.2.1,r)) z.2.2.2.2=0):=by
  obtain ⟨a,ha',ha''⟩:=exists_between hd
  obtain ⟨b,hb⟩:=exists_gt (max 0 (fderiv ℝ (dr F) (w,x) (d,0)))
  obtain ⟨hb,hb'⟩:=max_lt_iff.mp hb
  have hc:Continuous (fun p:Key E=>a+b*(p.2.2.2.2-p.2.1)):=by fun_prop
  have hp:Continuous (fun p:Key E=>p.2.2.2.2):=by fun_prop
  let v:Key E:=(w,x,d,0,x)
  have hl:a+b*(v.2.2.2.2-v.2.1)<0:=by simpa [v]
  filter_upwards [variation ha ha',variation (analytic ha) hb',shape (d:=d) ha hh,
    (hc.continuousAt (x:=v)).eventually_lt_const hl,(hp.continuousAt (x:=v)).eventually_const_lt hx] with z hu hv hs hk hy ht hr he hh hn
  rcases z with ⟨w,r,l,t,y⟩
  dsimp only at hk hy ht hr he hh hn
  let g:=fun x=>F (w+t • l,x)
  have hf (v) (hm:v∈span r y):g v-F (w,v)<a*t:=drift ht (fun s hs=>hu _ hs _ hm)
  have hj:=hf r enter
  change g y=0 ∧ deriv g y=0 at hn
  rw [hr,sub_zero] at hj
  have hk':a*t<0:=mul_neg_of_neg_of_pos ha'' ht
  rcases lt_trichotomy y r with hm|rfl|hm
  · have hi:=hf y leave;rw [hn.1] at hi
    exact (sub_nonneg.mpr (hh _ ⟨hy,hm⟩)).not_gt (hi.trans hk')
  · exact (hj.trans hk').ne hn.1
  have he':deriv g r<b*t:=by
    have hi:=drift (F:=dr F) (w:=w) (d:=l) (r:=r) ht (fun s hs=>hv _ hs _ enter)
    change deriv g r-deriv (fun x=>F (w,x)) r<b*t at hi
    rwa [he,sub_zero] at hi
  have ht':t∈Icc 0 t:=⟨ht.le,le_rfl⟩
  obtain ⟨s,hs',he⟩:=mean (f:=g) (fun x hx=>(sectionD (hu _ ht' _ (middle hx)).1).differentiableAt) hm
  have h₁:∀x∈Icc r y,DifferentiableAt ℝ (deriv g) x:=fun x hx=>(sectionD (hv _ ht' _ (middle hx)).1).differentiableAt
  have h₂:∀x∈Icc r y,DifferentiableAt ℝ (deriv (deriv g)) x:=fun x hx=>(sectionD (hs.1 _ ht' _ (middle hx))).differentiableAt
  have h₃:(∀x∈Icc r y,deriv (deriv g) x<0) ∨ ∀x∈Icc r y,0<deriv (deriv (deriv g)) x:=by
    rcases hs.2 with h|h
    · left;exact fun x hx=>h _ ht' _ (middle hx)
    right;exact fun x hx=>h _ ht' _ (middle hx)
  have hi:=cap h₁ h₂ h₃ he'.le (hn.2.le.trans (mul_pos hb ht).le) hs'
  rw [hn.1] at he
  linarith only [he,hj,mul_neg_of_neg_of_pos hk ht,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hm.le)]
theorem no_neutral_iterated (ha:AnalyticAt ℝ F (w,x)) (hx:0<x) (hd:fderiv ℝ F (w,x) (d,0)<0)
    (hh:iteratedDeriv 2 (fun r=>F (w,r)) x<0 ∨ 0< iteratedDeriv 3 (fun r=>F (w,r)) x):
    ∀ᶠz:E×ℝ×E×ℝ×ℝ in 𝓝 (w,x,d,0,x),0<z.2.2.2.1→F (z.1,z.2.1)=0→deriv (fun r=>F (z.1,r)) z.2.1=0→
      (∀y∈Ioo 0 z.2.1,F (z.1,y)≤0)→¬(F (z.1+z.2.2.2.1 • z.2.2.1,z.2.2.2.2)=0 ∧
        deriv (fun r=>F (z.1+z.2.2.2.1 • z.2.2.1,r)) z.2.2.2.2=0):=by
  apply no_neutral ha hx hd
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hh
end Chambers.Ascend.Dune.Zephyr.Tidepool
