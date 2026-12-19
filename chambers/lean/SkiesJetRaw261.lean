import SkiesJetPlace261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
open Chambers.Affine Sct Sct.Cut
variable (P:Table) {x:Plane} {e:ℝ}
def carry (e:ℝ) (x:Plane):=liftD (site x) (P.lift e (site x))
def work (e:ℝ) (x:Plane):=P.wave e (site x)/(site x).1^2
def rawU (e:ℝ) (x:Plane):=P.rawC x-P.rawD x (P.carry e x)+fderiv ℝ (P.carry e) x (P.rawF x)
theorem raw_diff {f:ℝ→Plane} {v:Plane} (h:HasDerivAt f v 0):
    HasDerivAt (fun t=>P.rawF (f t)) (P.rawD (f 0) v) 0:=by
  have hx:HasDerivAt (fun t=>(f t).1) v.1 0:=h.fst
  have hy:HasDerivAt (fun t=>(f t).2) v.2 0:=h.snd
  have hl:=((hx.sub (hy.const_mul (P.k*P.V+1))).add ((hx.pow 2).const_mul P.k)).sub
    ((hx.const_mul (P.r*P.h)).mul hy)
  refine ((hl.sub ((hy.pow 2).const_mul (P.k*P.A*P.B*P.v))).prodMk ((hx.sub hy).add (hx.mul hy))).congr_deriv ?_
  ext <;> simp [rawD] <;> ring
theorem wedge_trace (x u v:Plane):wedge (P.rawD x u) v+wedge u (P.rawD x v)=P.rawT x*wedge u v:=by
  unfold wedge rawD rawT;rw [P.re];ring
theorem site_c (hx:0<(site x).1):ContDiffAt ℝ 1 site x:=by
  have he:0<1+x.2:=one_div_pos.mp hx
  unfold site;fun_prop (disch:=positivity)
theorem carry_c (ht:P.h<P.A) (hx:0<(site x).1) (hd:P.den (site x)≠0):ContDiffAt ℝ 1 (P.carry e) x:=by
  have he:=site_c hx
  have hl:ContDiffAt ℝ 1 (fun z=>P.lift e (site z)) x:=(P.lift_c ht hx hd e).comp _ he
  exact (hl.snd.sub hl.fst).prodMk (hl.fst.neg.div (he.fst.pow 2) (pow_ne_zero _ hx.ne'))
theorem at_site (h:P.Aligned) (hx:0<(site x).1):P.rawF x=liftD (site x) (P.dyn (site x)):=by
  simpa only [flow_site] using P.dynamics h hx
theorem carry_eq (h:P.Wobbles) (hx:0<(site x).1) (hd:P.den (site x)≠0):
    wedge (P.carry e x) (P.rawF x)=P.work e x:=by
  rw [carry,P.at_site h.1 hx,wedge_d,P.lift_eq h.2 hx hd];rfl
theorem work_diff (h:P.Aligned) (hx:0<(site x).1) {f:ℝ→Plane}
    (hf:f 0=x) (hp:HasDerivAt f (P.rawF x) 0):
    HasDerivAt (fun t=>P.work e (f t))
      ((P.step e (site x) (P.dyn (site x))+2*(site x).2*P.wave e (site x))/(site x).1^2) 0:=by
  have he:=site_diff hp (hf.symm ▸ one_div_pos.mp hx)
  rw [hf,P.at_site h hx] at he
  have hi:siteD x (liftD (site x) (P.dyn (site x)))=P.dyn (site x):=by
    nth_rw 1 [←flow_site x];exact cancelD hx _
  rw [hi] at he
  have hd:=P.wave_deriv e he (hf.symm ▸ hx)
  have hw:HasDerivAt (fun t=>(site (f t)).1) (P.dyn (site x)).1 0:=he.fst
  apply (hd.div (hw.pow 2) (by simpa [hf] using pow_ne_zero 2 hx.ne')).congr_deriv
  dsimp only [Pi.pow_apply];rw [hf,show (P.dyn (site x)).1= -(site x).1*(site x).2 from rfl]
  field_simp;ring
theorem raw_score (h:P.Wobbles) (hx:0<(site x).1) (hd:P.den (site x)≠0):
    wedge (P.rawU e x) (P.rawF x)=(P.margin (site x).1+e*P.help (site x))/(site x).1^2:=by
  let f:=Flux.ray x (P.rawF x)
  have he:f 0=x:=by simp [f,Flux.ray]
  have hp:HasDerivAt f (P.rawF x) 0:=Flux.ray_deriv ..
  have hm:=((P.carry_c (e:=e) h.2 hx hd).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp he.symm
  have ht:Tendsto (fun t=>site (f t)) (𝓝 0) (𝓝 (site x)):=
    (site_c hx).continuousAt.tendsto.comp (he ▸ hp.continuousAt.tendsto)
  have hh:(fun t=>wedge (P.carry e (f t)) (P.rawF (f t)))=ᶠ[𝓝 0](fun t=>P.work e (f t)):=by
    filter_upwards [ht.eventually (continuousAt_fst.eventually_const_lt hx),
      ht.eventually ((P.den_c hx).continuousAt.eventually_ne hd)] with t hj hk
    exact P.carry_eq h hj hk
  have hq:=(Flux.wedge_rate hm (P.raw_diff hp)).unique ((P.work_diff h.1 hx he hp).congr_of_eventuallyEq hh)
  simp only [comp_apply,he] at hq
  have hr:=P.wedge_trace x (P.carry e x) (P.rawF x)
  rw [P.carry_eq h hx hd] at hr
  have hu : wedge (P.rawU e x) (P.rawF x)=wedge (P.rawC x) (P.rawF x)-P.rawT x*P.work e x+
      (P.step e (site x) (P.dyn (site x))+2*(site x).2*P.wave e (site x))/(site x).1^2:=by
    unfold rawU wedge FourCycles.wedge at *
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
    linear_combination hq-hr
  have hc:=P.vary h.1 hx
  have hv:=P.trace_eq _ hx
  rw [flow_site] at hc hv
  rw [hu,hc,hv,P.at_site h.1 hx,wedge_d,work,←P.score h.2 _ hx e];ring
end Chambers.Skies.Median.Jet.Table