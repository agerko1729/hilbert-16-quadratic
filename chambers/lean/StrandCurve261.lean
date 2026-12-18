import StrandSplit261

/-! The stable and unstable arcs descend
    uniformly to a quadratic turning point. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

variable {v:Site} {c:Knot v} {j:ℝ} {a:Site→Plane}
variable (L:Way a c j)
def vert (w:Site×ℝ):=(vel (j • F w.1) (L.g w)).2
theorem vertical (w:Site×ℝ):vert L w=j*((L.g w).1*(L.g w).2+(decode w.1).A*(decode w.1).t):=by
  rw [vert,scaled,Params.field_eval]
  rfl
theorem base_point:L.g (v,0)=c.z 0:=by rw [L.same 0 le_rfl,ride,mul_zero]
theorem current:vel (j • F v) (L.g (v,0))=(j*(decode v).R ((decode v).A-c.M),0):=by
  rw [base_point,scaled,c.turn,Params.field_nullcline _ (sub_pos.mpr c.positive).ne']
  ext <;>simp
theorem still:vert L (v,0)=0:=by rw [vert,current]
theorem analytic_vert (hq:0<v.1.1) {t:ℝ} (ht:t<L.δ):AnalyticAt ℝ (vert L) (v,t):=by
  have hf:ContDiff ℝ ω (fun u:Coeff×Plane=>(vel (j • u.1) u.2).2):=by unfold vel hom;fun_prop
  have hs:ContDiffAt ℝ ω (fun z:Site×ℝ=>F z.1) (v,t):=(model_analytic hq).contDiffAt.comp (f:=Prod.fst) (v,t) contDiffAt_fst
  exact (hf.contDiffAt.comp (v,t) (hs.prodMk (L.solve.self_of_nhds t ht).1.contDiffAt)).analyticAt
theorem accel (hj:j^2=1):HasDerivAt (fun t=>vert L (v,t))
    (((decode v).A-c.M)*(decode v).R ((decode v).A-c.M)) 0:=by
  have hd:= (L.solve.self_of_nhds 0 L.pos).2
  change HasDerivAt _ (vel (j • F v) (L.g (v,0))) 0 at hd
  rw [current] at hd
  have h₁:HasDerivAt (fun t=>(L.g (v,t)).1) (j*(decode v).R ((decode v).A-c.M)) 0:=hd.fst
  have h₂:HasDerivAt (fun t=>(L.g (v,t)).2) 0 0:=hd.snd
  simp only [vertical]
  apply (((h₁.mul h₂).add_const _).const_mul j).congr_deriv
  rw [base_point,c.turn]
  linear_combination ((decode v).A-c.M)*(decode v).R ((decode v).A-c.M)*hj
theorem rise (hj:j^2=1) (hq:0<v.1.1):0<fderiv ℝ (vert L) (v,0) (0,1):=by
  have hD:HasDerivAt (fun s:ℝ=>(v,s)) (0,1) 0:=(hasDerivAt_const (0:ℝ) v).prodMk (hasDerivAt_id' (0:ℝ))
  have he:=((analytic_vert L hq L.pos).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hD).unique (accel L hj)
  rw [he]
  exact mul_pos (sub_pos.mpr c.positive) (ChamberLoopGeometry.bottom c)
theorem previous (hj:j^2=1) {t:ℝ} (ht:t<0):vert L (v,t)<0:=by
  rw [vert,L.same _ ht.le,scaled]
  have he:=c.advance (-j) (-t) (by rwa [neg_sq]) (neg_pos.mpr ht)
  simpa only [ride,Prod.smul_snd,smul_eq_mul,neg_mul,mul_neg,neg_neg,neg_pos] using he

theorem earlier (hj:j^2=1) (hq:0<v.1.1) {b:ℝ} (hb:b<0):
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
end Chambers.Sct.Jump.Wire
