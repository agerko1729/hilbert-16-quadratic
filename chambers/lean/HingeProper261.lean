import HingeChoice261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {c:ℝ}
open FourCycles Confinement One.Stable Ascend
open Tests (Ceiling)
open Corners (pushed restore drift)
structure Proper (p:Raw):Prop where
  left: -(1/2)<p.q
  right:p.q<0
  least:0≤(Tests.chart p).score
theorem Order.proper (h:Order p) (ht:tr p.make m≠0) (hm:m∈(field p.make).marks):Proper p:=by
  rw [Tests.spec] at hm
  rw [←field_trace,Tests.spec] at ht
  exact ⟨lt_of_le_of_ne h.1 ((Tests.chart p).half_ne hm ht h.2.2).symm,h.2.1,h.2.2⟩
theorem Proper.uphill (h:Proper p):
    ∀ᶠ t in 𝓝[>] (0:ℝ),0<(Tests.chart (Corners.push p m t)).score:=by
  let W:ℝ→ℝ:=fun t=>(1-p.q)*(1+2*p.q)^2+p.q*(1+p.q)*(2*p.B*t+t^3)
  have ha:0<1-p.q:=by linarith [h.right]
  have hb:0<1+2*p.q:=by linarith [h.left]
  have hp:0<W 0:=by simp only [W,mul_zero,zero_pow (by norm_num:3≠0),add_zero];positivity
  have hc:Continuous W:=by unfold W;fun_prop
  filter_upwards [eventually_mem_nhdsWithin,((hc.tendsto 0).eventually (Ioi_mem_nhds hp)).filter_mono nhdsWithin_le_nhds] with t ht hv
  have he:(Tests.chart (Corners.push p m t)).score=(Tests.chart p).score+t*W t:=by
    change (1-p.q)*(1+2*p.q)^2*(p.C+t)+p.q*(1+p.q)*(p.B+t^2)^2=(1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*p.B^2+t*W t
    dsimp [W];ring
  exact (add_pos_of_nonneg_of_pos h.least (mul_pos ht hv)).trans_eq he.symm
theorem tend (he:vel p.make m=0):
    Tendsto (fun t:ℝ=>((Corners.push p m t).make,Corners.shift m t)) (𝓝[>] 0) (𝓝 (p.make,m)):=by
  have hc:Continuous (fun t:ℝ=>((Corners.push p m t).make,Corners.shift m t)):=by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      fin_cases i <;>simp [Raw.make,Corners.push] <;>fun_prop
    unfold Corners.shift;fun_prop
  simpa [restore he,Corners.shift] using ((hc.tendsto 0).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))

theorem Proper.move (h:Proper p) (hy:0<m.2):∀ᶠ t in 𝓝[>] (0:ℝ),Strict (Corners.push p m t):=by
  filter_upwards [h.uphill (m:=m),drift m.1 1 (by decide),drift p.B 2 (by decide)] with t ha hb hc
  rw [pow_one] at hb
  exact ⟨h.left,h.right,ha,hc,mul_ne_zero (neg_ne_zero.mpr hb) hy.ne'⟩
theorem Target.ceiling (hp:Target f m) (hy:0<m.2):Ceiling (field f) m:=by
  rcases hp with ⟨b,rfl,hb,ht⟩|⟨b,rfl,hb⟩
  · rw [←field_trace,model_field] at ht
    exact (Rock.castn hb hy ht).ceiling
  exact (Rock.castp hb hy).ceiling
theorem Pick.ceiling (hp:Pick f m):Ceiling (field f) m:=by
  obtain ⟨_,_,_,_,hc,hh,hy,ht⟩:=hp
  exact Ceiling.unscale hc (Ceiling.unpush hh (ht.ceiling hy))
theorem mark (hm:2≤(sizes f m).2):m∈(field f).marks:=by
  change ((field f).nest m).Nonempty
  by_contra! h
  rw [sizes,h,encard_empty] at hm
  norm_num at hm
theorem under (h:Order p) (ht:0<tr p.make m) (he:vel p.make m=0) (hy:0<m.2)
    (hz:Hot p.make z) (hn:Enough p.make m):
    ∃ᶠv in 𝓝 (p.make,m),vel v.1 v.2=0 ∧ Pick v.1 v.2:=by
  have hm:=mark (hn.me he)
  have hl:=h.proper ht.ne' hm
  have hv:=tend he
  apply hv.frequently
  apply Eventually.frequently
  filter_upwards [hl.move hy,hv.eventually hn.near,hv.fst_nhds.eventually hz.near,
    hv.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt ht)] with t hs hn hz ht
  obtain ⟨w,hw⟩:=hz
  exact ⟨pushed p m t,select hs ht (pushed p m t) hy hn hw⟩

end Chambers.Hinge
