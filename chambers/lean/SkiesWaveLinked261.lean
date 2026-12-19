import SkiesWaveExit261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel
variable {p C s:ℝ} {x y:Box} {w:Data}
theorem fair_lift (h:w.Roots) (hw:Weak w) (hf:TraceWall.Fair w.f) {s:ℝ} (hs:s≠0):Lifted s w:=by
  have ht:=weak_turn h hw
  refine ⟨h.regular_roots,h.chart.infty.1,hf,⟨h.zn.2.1,?_,h.marked.2.1.2,hs⟩,
    ⟨h.zn.2.2,?_,h.marked.2.2.2,one_ne_zero⟩,?_,fun x hx=>.inl (weak_unique h ht x hx)⟩
  · change 0≤s*tr w.f w.q;rw [hw,mul_zero]
  · change 0≤1*tr w.f w.r;rw [one_mul];exact (exclusive h ht).2.2.le
  exact fun e=>((neg_neg_of_pos h.hC).trans h.v).ne (congrArg Prod.fst e)

theorem spot (hc:0<C) (hx:Base p x):ContinuousAt (fun y=>target (data p C y)) x:=by
  have hf:ContinuousAt (fun y=>(data p C y).f) x:=by
    have he:Continuous (fun y=>(F p C y 0).f):=(field_ct p C).comp (f:=fun y=>(y,0)) (continuous_id.prodMk continuous_const)
    apply he.continuousAt.congr_of_eventuallyEq
    filter_upwards [near_base hx] with y hy;rw [zeroF hc hy]
  have hq:Continuous (fun y=>(data p C y).q):=by simp only [Data.zenith,data,cut];fun_prop
  have hr:ContinuousAt (fun y=>(data p C y).r) x:=by
    have hk:Continuous (fun y=>(data p C y).v):=by unfold data cut c;fun_prop
    simp only [Data.mark];exact hk.continuousAt.prodMk (continuousAt_const.div hk.continuousAt (hx.roots hc).v.ne')
  exact hf.prodMk (hq.continuousAt.prodMk hr)
theorem maps (hc:0<C) {A:Set Box} (h:∀y∈A,Base p y ∧ Lifted s (data p C y))
    (ht:JoinedIn A x y):Lane s (data p C x) (data p C y):=
  (ht.map (f:=fun y=>target (data p C y)) (fun y hy=>(spot hc (h y hy).1).continuousWithinAt)).mono
    (by rintro _ ⟨w,hw,rfl⟩;exact (h w hw).2)
theorem joins (hc:0<C) (hx:Base p x) (hf:Lifted s (data p C x)):
    ∀ᶠ y in 𝓝 x,Lane s (data p C x) (data p C y):=by
  have hh:∀ᶠ g in 𝓝 (data p C x).f,TraceWall.Fair g:=eventually_eventually_nhds.mpr hf.fair
  have hm:∀ᶠ y in 𝓝 x,Base p y ∧ Lifted s (data p C y):=by
    filter_upwards [near_base hx,(spot hc hx).fst.tendsto.eventually hh] with y hy hh
    exact ⟨hy,fair_lift (hy.roots hc) (hy.weak hc) hh hf.first.ne⟩
  obtain ⟨r,hr,hb⟩:=Metric.mem_nhds_iff.mp hm
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have ho:=Metric.mem_ball_self (x:=x) hr
  exact maps hc (fun _ h=>hb h) (((convex_ball x r).isPathConnected ⟨x,ho⟩).joinedIn x ho y hy)
theorem raised (hc:0<C) (hx:x∈area p C):Lifted 1 (data p C x):=by
  apply lift_clean (hx.1.roots hc) one_ne_zero (ellneg hc hx.1.toBase hx.2.1).ne
  rw [Data.zenith];exact hx.2.2
theorem linked (hc:0<C) (hx:x∈area p C):Jet.Linked (data p C x):=by
  obtain ⟨y,hy,hb,hw⟩:=escape hc hx
  have hp:Lifted 1 (data p C y)∧Jet.Linked (data p C y):=hw.elim (fun h=>⟨h.lift,h.linked⟩) (fun h=>⟨h.lift,h.linked⟩)
  obtain ⟨z,hz,hj⟩:=((mem_closure_iff_frequently.mp hy).and_eventually (joins hc hb hp.1)).exists
  have hu:Lane 1 (data p C x) (data p C z):=maps hc (A:=area p C) (fun _ h=>⟨h.1.toBase,raised hc h⟩) hz.1
  exact hp.2.prepend (hu.trans hj.symm)
theorem clear_linked (h:w.Roots) (hu:test w≤0) (he:ell w<0) (hs:Hopf.Clean w.f w.q):Jet.Linked w:=by
  rcases le_or_gt 0 (H w) with hh|hh
  · exact (show Land w from ⟨h,hs.trace,hu,hh⟩).linked
  rcases le_or_gt (bar w) 0 with hb|hb
  · exact (show Head w from ⟨h,hs.trace,hu,hb⟩).linked
  let x:=point w
  let p:=w.k-1
  have hx:Base p x:=base h
  have hk:data p w.C x=w:=back h hs.trace
  have h₁:=hx.idH h.hC
  have h₂:=Base.idB p w.C x
  have h₃:=hx.idL h.hC
  rw [hk] at h₁ h₂ h₃
  have hv:Range p x:=⟨hx,pos_of_mul_neg_right (h₁.symm.trans_lt hh) (neg_nonpos.mpr h.hC.le),
    pos_of_mul_pos_right (hb.trans_eq h₂) (sq_nonneg _)⟩
  rw [coeff h,h₃] at he
  have ht:L p x<0:=neg_of_mul_neg_right he (mul_pos h.hC (span_pos h)).le
  have hr:Clear p w.C x:=by unfold Clear;rw [hk];rwa [Data.zenith] at hs
  rw [←hk];exact linked h.hC ⟨hv,ht,hr⟩
end Chambers.Skies.Median.Coast.Wave