import JettyInfo261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Flex
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move outer Splits)
variable {v:Site} {c:Knot v} {j:ℝ} {a:Site→Plane}
variable (L:Way a c j)
theorem analytic_vert (hq:0<1+2*v.1.1) {t:ℝ} (ht:t<L.δ):AnalyticAt ℝ (vert L) (v,t):=by
  have hf:ContDiff ℝ ω (fun u:Coeff×Plane=>(vel (j • u.1) u.2).2):=by unfold vel hom;fun_prop
  have hs:ContDiffAt ℝ ω (fun z:Site×ℝ=>F z.1) (v,t):=(Freg hq).contDiffAt.comp (f:=Prod.fst) (v,t) contDiffAt_fst
  exact (hf.contDiffAt.comp (v,t) (hs.prodMk (L.solve.self_of_nhds t ht).1.contDiffAt)).analyticAt
theorem rise (hj:j^2=1) (hq:0<1+2*v.1.1):0<fderiv ℝ (vert L) (v,0) (0,1):=by
  have hD:HasDerivAt (fun s:ℝ=>(v,s)) (0,1) 0:=(hasDerivAt_const (0:ℝ) v).prodMk (hasDerivAt_id' (0:ℝ))
  have he:=((analytic_vert L hq L.pos).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hD).unique (accel L hj)
  rw [he]
  exact mul_pos (sub_pos.mpr c.positive) (ChamberLoopGeometry.bottom c)
theorem earlier (hj:j^2=1) (hq:0<1+2*v.1.1) {b:ℝ} (hb:b<0):
    ∀ᶠ w in 𝓝 v,∀ t≤b,vert L (w,t)<0:=by
  have ht:∀ᶠ w in 𝓝 v ×ˢ atBot,vert L w<0:=by
    apply L.dips
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    have hu:=previous L hj ht
    rw [vert,L.same _ ht.le] at hu
    exact hu
  obtain ⟨P,hP,Q,hQ,hr⟩:=eventually_prod_iff.mp ht
  obtain ⟨a,ha⟩:=eventually_atBot.mp hQ
  have he:∀ᶠ w in 𝓝 v,∀ t∈Icc a b,vert L (w,t)<0:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have ho:=ht.2.trans_lt hb
    exact (analytic_vert L hq (ho.trans L.pos)).continuousAt.eventually_lt_const (previous L hj ho)
  filter_upwards [hP,he] with w hw he t ht
  exact (le_total t a).elim (fun h=>hr hw (ha _ h)) (fun h=>he _ ⟨h,ht⟩)
private theorem pick {H:Site×ℝ→ℝ} (hs:AnalyticAt ℝ H (v,0)) (he:H (v,0)=0)
    (hz:fderiv ℝ H (v,0) (0,1)≠0):∃ y:Site→ℝ,y v=0 ∧ AnalyticAt ℝ y v ∧ ∀ᶠ w in 𝓝 v,H (w,y w)=0:=by
  have hc:ContDiffAt ℝ ω H (v,0):=hs.contDiffAt
  have hn:(ω:WithTop ℕ∞)≠0:=by simp
  have hi:(fderiv ℝ H (v,0) ∘L .inr ℝ Site ℝ).IsInvertible:=by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hz),?_⟩
    ext;simp
  exact ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt,(hc.eventually_apply_implicitFunction hn hi).mono (fun _ h=>h.trans he)⟩
private theorem prior {G:Site×ℝ→ℝ} {y:Site→ℝ} {δ:ℝ} (hd:0<δ)
    (hs:AnalyticAt ℝ G (v,0)) (he:0<deriv (fun t=>G (v,t)) 0) (hv:y v=0)
    (hy:AnalyticAt ℝ y v) (hk:∀ᶠ w in 𝓝 v,G (w,y w)=0)
    (hr:∀ b:ℝ,b<0 → ∀ᶠ w in 𝓝 v,∀ t≤b,G (w,t)<0):
    ∀ᶠ w in 𝓝 v,y w<δ ∧ G (w,y w)=0 ∧ ∀ t<y w,G (w,t)<0:=by
  have ht: Tendsto y (𝓝 v) (𝓝 0):=by rw [←hv];exact hy.continuousAt
  obtain ⟨P,hP,V,hV,h⟩:=mem_nhds_prod_iff.mp (Ascend.Motion.spread hs he)
  obtain ⟨b,d,hbd,hint⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [hP,ht.eventually_mem (isOpen_Ioo.mem_nhds hbd),ht.eventually_lt_const hd,
    hk,hr b hbd.1] with w hw hy hδ hk he'
  refine ⟨hδ,hk,fun t ht=>?_⟩
  rcases le_or_gt t b with htb|htb
  · exact he' t htb
  have hp(x:ℝ) (hx:x∈Ioo b d):0<deriv (fun t=>G (w,t)) x:=
    h (show (w,x)∈P ×ˢ V from ⟨hw,hint hx⟩)
  have hm:StrictMonoOn (fun t=>G (w,t)) (Ioo b d):=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht=>(differentiableAt_of_deriv_ne_zero (hp t ht).ne').continuousAt.continuousWithinAt)
      (fun t ht=>hp _ (interior_subset ht))
  exact (hm ⟨htb,ht.trans hy.2⟩ hy ht).trans_eq hk
theorem turn (hj:j^2=1) (hq:0<1+2*v.1.1):Nonempty (Turn L):=by
  have hs:=analytic_vert L hq L.pos
  obtain ⟨y,hv,hy,hk⟩:=pick hs (still L) (rise L hj hq).ne'
  have he:0<deriv (fun t=>vert L (v,t)) 0:=by
    rw [(accel L hj).deriv];exact mul_pos (sub_pos.mpr c.positive) (ChamberLoopGeometry.bottom c)
  exact ⟨⟨y,hv,hy,prior L.pos hs he hv hy hk (fun _ h=>earlier L hj hq h)⟩⟩

end Chambers.Sct.Jump.Wire.Flex