import InletTwin261

/-! The shift in the complementary secant chart fixes
    the two marks, the saddle line and the three directions. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def cutTime (t:ℝ):=t+(a.w-a.skew t)/a.w
def stop (t:ℝ):=min a.cap (a.cutTime t)
namespace Seat
variable {a} (h:a.Seat t)
include h
theorem factor (s:ℝ):a.bias t s*(a.w-a.skew t)=s-t:=div_mul_cancel₀ _ (sub_pos.mpr h.span).ne'
theorem chart_wall (p:Plane):a.wall (act (a.axes t) p)=
    a.half*a.spread*(p.1+(1-(a.twin t).ρ)-(a.twin t).μ*p.2):=by
  have he:=h.shape
  have hk:=h.term
  change _=a.half*a.spread*(p.1+(1-(a.twin t).ρ)-a.incline t*p.2)
  simp only [wall,act,axes,skew,spread] at *
  linear_combination -he + a.half*p.2*hk
omit h in
theorem chart_drift (a:Sheet) (t:ℝ) (p:Plane):a.drift (act (a.axes t) p)= -a.half*a.q*(a.w-a.skew t)*p.2:=by
  unfold drift act axes;ring
theorem yshift (s:ℝ) (p:Plane):(vel (a.slide t s) (act (a.axes t) p)).2=a.half*(
    (a.w-1)*p.1+(s+a.skew t-1-t)*p.2+a.half*(p.1+p.2)*(a.w*p.1+a.skew t*p.2)):=by
  simp [vel,hom,slide,act,axes]
  linear_combination a.half*p.2*(h.factor s)
theorem push (s:ℝ):Pushes (a.axes t) 0 ((a.twin t).turn s) (a.slide t s):=by
  let b:=a.twin t
  apply Binest.push_vel h.direct.ne'
  intro p
  rw [add_zero]
  have h₁:=a.splits (t:=t) (s:=s) (act (a.axes t) p)
  rw [h.chart_wall,chart_drift a t] at h₁
  have hm:=(a.twin t).spec (by norm_num:(1:ℝ)^2=1) (s-(a.twin t).β) p
  change vel (b.turn s) p=_ at hm
  have hy:(vel (a.slide t s) (act (a.axes t) p)).2=(act (a.axes t) (vel (b.turn s) p)).2:=by
    rw [h.yshift,hm]
    change _=a.half*(-b.g*p.2*(p.1+(1-1*b.ρ)-1*b.μ*p.2))+a.half*(
      b.v*((p.1+1)^2-1)+b.β*1*(p.1+1)*p.2+b.c*p.2^2+(s-b.β)*p.2)
    have hq:=h.shape
    have hs:=h.term
    dsimp [b,twin] at hq ⊢
    linear_combination a.half*(p.2*(a.skew_eq t)+a.q*p.2*hq-a.q*a.half*p.2^2*hs-p.1*h.twice)
  refine Prod.ext ?_ hy
  rw [hy,hm] at h₁
  rw [hm]
  simp only [act,axes,one_mul,mul_one,twin] at h₁ ⊢
  linear_combination h₁
theorem match_field:Pushes (a.axes t) 0 ((a.twin t).turn t) (a.F t):=(a.base_slide t) ▸ h.push t
theorem rail:(a.twin t).RailData:=by
  have ht:=h.match_field.inverse
  have hi:=Frames.transport ht (h.1.range t).sector.infty.1
  have he:=(a.twin t).frame (by norm_num:(1:ℝ)^2=1) (t-(a.twin t).β)
  have hi':=Frames.transport he.inverse hi
  exact ⟨h.good,h.inc.ne',h.cross,((a.twin t).delta_eq _ 0).trans_ne ((infinity_regular_iff _).mp hi').2⟩
theorem disc:(a.twin t).disc=a.Δ:=by
  have ht:=(h.match_field.eigenvalues 0).2
  rw [act_zero,add_zero,(a.mark t).2.2,(a.twin t).turn_index] at ht
  exact ht.symm
theorem cap:(a.twin t).cap=a.cap:=by rw [Twin.Pair.cap,h.disc];rfl
theorem ahead:t<a.cutTime t:=lt_add_of_pos_right t (div_pos (sub_pos.mpr h.span) (one_pos.trans h.hi))
theorem ratio (s:ℝ):1-a.w*a.bias t s=a.w*(a.cutTime t-s)/(a.w-a.skew t):=by
  unfold cutTime bias;field_simp [(one_pos.trans h.hi).ne',(sub_pos.mpr h.span).ne'];ring
theorem vertical (hs:s<a.cutTime t):Face (a.slide t s):=by
  have hb:0<1-a.w*a.bias t s:=by rw [h.ratio];exact div_pos (mul_pos (one_pos.trans h.hi) (sub_pos.mpr hs)) (sub_pos.mpr h.span)
  have hx:0<1-a.bias t s:=by
    rcases lt_or_ge (a.bias t s) 0 with he|he
    · linarith only [he]
    linarith only [hb,mul_nonneg (sub_nonneg.mpr h.hi.le) he]
  apply horizontal (by simp [slide,vel,hom]) rfl one_pos h.1.1.1 h.1.1.2 hx h.1.2.2.2.1
  · simpa [slide] using h.1.2.2.2.1
  simp [slide];linarith only [hb]
end Seat
end Sheet
end Chambers.Sct.Inlet
