import JettyBase261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
def weight (v:Space) (s y:ℝ):=accel v y (edge v y)+s*edge v y
theorem chord (a s y:ℝ) (v:Space):a*weight v s y=(a-y)*weight v s 0+y*weight v s a:=by
  unfold weight accel edge;ring
theorem interp (hx:0<x) (hy:y∈Icc 0 x) (hl:b<weight v s 0) (ht:b<weight v s x):b<weight v s y:=by
  rcases hy.1.eq_or_lt with rfl|h
  · exact hl
  apply (mul_lt_mul_iff_right₀ hx).mp
  rw [chord x s y v]
  linarith only [mul_lt_mul_of_pos_left ht h,mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr hy.2)]
namespace Basis
variable (h:Basis v)
include h
theorem rates:ContinuousAt N v ∧ ContinuousAt B v ∧ ContinuousAt t v ∧ ContinuousAt lag v:=by
  have ha:0<v.1.1:=h.lo
  have hb:0<1-2*v.1.1:=h.den
  unfold N B lag t H r
  exact ⟨by fun_prop (disch:=positivity),by fun_prop (disch:=positivity),
    by fun_prop (disch:=positivity),by fun_prop (disch:=positivity)⟩
theorem stable:∀ᶠ w in 𝓝 v,Basis w:=by
  have hu:=h.rates.2.2.1
  have hs:ContinuousAt (fun w=>H w*(1-H w)*t w^2*r w^2) v:=by unfold H r;fun_prop
  have hk:ContinuousAt (fun w=>1+H w) v:=by unfold H;fun_prop
  filter_upwards [continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds h.lo h.hi),hs.eventually_lt hk h.ratio]
    with w hw he
  exact ⟨hw.1,hw.2,he⟩
theorem continuity (y:ℝ):ContinuousAt (fun a:Space×ℝ=>weight a.1 s a.2) (v,y):=by
  obtain ⟨hN,hB,_⟩:=h.rates
  have hp:=zero_lt_one.trans h.size
  unfold weight accel edge H r e
  fun_prop (disch:=positivity)
theorem velocity (he:e v=0):∃s∈Ioo (2*H v) 1,0<weight v s 0:=by
  have hc:Continuous (fun s=>weight v s 0):=by unfold weight;fun_prop
  have ht:0<weight v 1 0:=by simp [weight,edge,accel,he];linarith only [h.slope]
  exact ((show ∀ᶠ s in 𝓝[<] (1:ℝ),s∈Ioo (2*H v) 1 from Ioo_mem_nhdsLT (sub_pos.mp h.den)).and
    ((hc.continuousAt.eventually_const_lt ht).filter_mono nhdsWithin_le_nhds)).exists
theorem choose (he:e v=0) (hs:0<weight v s 0):∃U>N v,∃b>0,∀ᶠ w in 𝓝 v,∀ y∈Icc 0 U,b<weight w s y:=by
  have hu:0<weight v s (N v):=by
    have hp:0<N v:=zero_lt_one.trans h.size
    simp [weight,edge,accel,he,hp.ne'];linarith only [h.tilt]
  have hc:Continuous (weight v s):=by unfold weight accel edge;fun_prop
  obtain ⟨U,hU,hu⟩:=(eventually_mem_nhdsWithin.and ((hc.continuousAt.eventually_const_lt hu).filter_mono
    (show 𝓝[>] (N v)≤𝓝 (N v) from nhdsWithin_le_nhds))).exists
  obtain ⟨b,hb,hx⟩:=exists_between (lt_min hs hu)
  have hk (y:ℝ):ContinuousAt (fun w=>weight w s y) v:=
    (h.continuity y).comp (f:=fun w=>(w,y)) (x:=v) (continuousAt_id.prodMk continuousAt_const)
  refine ⟨U,hU,b,hb,?_⟩
  filter_upwards [(hk 0).eventually_const_lt (lt_min_iff.mp hx).1,(hk U).eventually_const_lt (lt_min_iff.mp hx).2] with w hl hr y hy
  exact interp ((zero_lt_one.trans h.size).trans hU) hy hl hr
end Basis
end Chambers.Jetty.Triangle