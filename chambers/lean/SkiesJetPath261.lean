import SkiesJetCode261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel Trine
variable {w:Data}
theorem fair_lift (h:Sheet w) (hf:TraceWall.Fair w.f) {s:ℝ} (hs:s≠0):Lifted s w:=by
  have ht:=weak_turns h.h h.ht
  refine ⟨h.h.regular_roots,h.h.chart.infty.1,hf,⟨h.h.zn.2.1,?_,h.h.marked.2.1.2,hs⟩,
    ⟨h.h.zn.2.2,?_,h.h.marked.2.2.2,one_ne_zero⟩,?_,fun x hx=>.inl (weak_unique h.h ht x hx)⟩
  · change 0≤s*tr w.f w.q;rw [h.ht,mul_zero]
  · change 0≤1*tr w.f w.r;rw [one_mul];exact (exclusive h.h ht).2.2.le
  exact fun e=>((neg_neg_of_pos h.h.hC).trans h.h.v).ne (congrArg Prod.fst e)
namespace Patch
variable {p C s:ℝ} {x y:Patch} {e:Bool}
theorem field_ct (p C t:ℝ):Continuous (fun x:Patch=>(atRate (model p x C) t).f):=by
  let W:=fun x:Patch=>(atRate (model p x C) t).row 1
  let u:=fun x:Patch=>(atRate (model p x C) t).m/1
  have hu:Continuous u:=by simp only [u,atRate,rate,model,cut,Data.m,Data.N,Data.U₁,Data.skew];fun_prop
  have hb:Continuous (fun x:Patch=>(W x).base):=by
    apply continuous_pi;intro i
    fin_cases i <;> simp [FourRoots.Row.base,FourRoots.Row.data,Duet.Hyper.Data.make,Chart.rect,
      Duet.Hyper.Data.j,Duet.Hyper.Data.d,Duet.Hyper.Data.e,Duet.Hyper.Data.c,W,Data.row,atRate,model,cut,Data.skew] <;>fun_prop
  have hc:Continuous (fun v:Coeff×ℝ=>Chart.Tilt.move v.1 v.2):=
    SaddleForm.left_cont continuous_fst (by unfold Chart.Tilt.matrix;fun_prop)
  change Continuous (fun x=>Chart.Tilt.move (W x).base (u x))
  exact hc.comp (f:=fun x=>((W x).base,u x)) (hb.prodMk hu)
theorem sheet_near (hx:Sheet (model p x C)):∀ᶠ y in 𝓝 x,Sheet (model p y C):=by
  have ht:Continuous (fun y=>test (model p y C)):=by unfold test model cut;fun_prop
  have hv:Continuous (fun y=>(model p y C).v):=by unfold model cut;fun_prop
  have ha:Continuous (fun y=>(model p y C).A):=by unfold model cut;fun_prop
  have hb:Continuous (fun y=>(model p y C).B):=by unfold model cut;fun_prop
  filter_upwards [ht.continuousAt.eventually_const_lt hx.hs,hv.continuousAt.eventually_const_lt hx.h.v,
    hb.continuousAt.eventually_lt ha.continuousAt hx.h.hA,hb.continuousAt.eventually_const_lt hx.h.hB] with y hy hv ha hb
  have hr:(model p y C).Roots:=⟨hx.h.k,ha,hb,hx.h.hC,hv⟩
  exact ⟨hr,cut_weak hr,hy⟩
theorem sheet_ct (hx:Sheet (model p x C)):ContinuousAt (fun y=>target (model p y C)) x:=by
  have hf:ContinuousAt (fun y=>(model p y C).f) x:=by
    apply (field_ct p C 0).continuousAt.congr_of_eventuallyEq
    filter_upwards [sheet_near hx] with y hy;rw [rzero hy.h hy.ht]
  have hq:Continuous (fun y=>(model p y C).q):=by simp only [Data.zenith,model,cut];fun_prop
  have hr:ContinuousAt (fun y=>(model p y C).r) x:=by
    have hk:Continuous (fun y=>(model p y C).v):=by unfold model cut;fun_prop
    simp only [Data.mark];exact hk.continuousAt.prodMk (continuousAt_const.div hk.continuousAt hx.h.v.ne')
  exact hf.prodMk (hq.continuousAt.prodMk hr)
theorem sheet_maps {A:Set Patch} (h:∀y∈A,Sheet (model p y C) ∧ Lifted s (model p y C))
    (ht:JoinedIn A x y):Lane s (model p x C) (model p y C):=
  (ht.map (f:=fun y=>target (model p y C)) (fun y hy=>(sheet_ct (h y hy).1).continuousWithinAt)).mono
    (by rintro _ ⟨w,hw,rfl⟩;exact (h w hw).2)
theorem sheet_join (hx:Sheet (model p x C)) (hf:Lifted s (model p x C)):
    ∀ᶠ y in 𝓝 x,Lane s (model p x C) (model p y C):=by
  have hh:∀ᶠ g in 𝓝 (model p x C).f,TraceWall.Fair g:=eventually_eventually_nhds.mpr hf.fair
  have hm:∀ᶠ y in 𝓝 x,Sheet (model p y C) ∧ Lifted s (model p y C):=by
    filter_upwards [sheet_near hx,(sheet_ct hx).fst.tendsto.eventually hh] with y hy hh
    exact ⟨hy,fair_lift hy hh hf.first.ne⟩
  obtain ⟨r,hr,hb⟩:=Metric.mem_nhds_iff.mp hm
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have ho:=Metric.mem_ball_self (x:=x) hr
  exact sheet_maps (fun _ h=>hb h) (((convex_ball x r).isPathConnected ⟨x,ho⟩).joinedIn x ho y hy)
end Patch
end Chambers.Skies.Median.Jet