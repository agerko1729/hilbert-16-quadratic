import StrandCurve261

/-! Compare saddle branches at their minima.
    The Melnikov derivative does not change. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

variable {v:Site} {c:Knot v} {j:ℝ} {a:Site→Plane} (L:Way a c j)
structure Turn where
  time:Site→ℝ
  base:time v=0
  smooth:AnalyticAt ℝ time v
  flow:∀ᶠ w in 𝓝 v,time w<L.δ ∧ vert L (w,time w)=0 ∧ ∀ t<time w,vert L (w,t)<0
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
theorem turn (hj:j^2=1) (hq:0<v.1.1):Nonempty (Turn L):=by
  have hs:=analytic_vert L hq L.pos
  obtain ⟨y,hv,hy,hk⟩:=pick hs (still L) (rise L hj hq).ne'
  have he:0<deriv (fun t=>vert L (v,t)) 0:=by
    rw [(accel L hj).deriv];exact mul_pos (sub_pos.mpr c.positive) (ChamberLoopGeometry.bottom c)
  exact ⟨⟨y,hv,hy,prior L.pos hs he hv hy hk (fun _ h=>earlier L hj hq h)⟩⟩
variable {L}
namespace Turn
variable (h:Turn L)
def height (w:Site):=(L.g (w,h.time w)).2
theorem value:h.height v=(decode v).A-c.M:=by rw [height,h.base,base_point,c.turn]
theorem analytic:AnalyticAt ℝ h.height v:=by
  have hK:ContDiffAt ℝ ω L.g (v,h.time v):=by rw [h.base];exact (L.solve.self_of_nhds 0 L.pos).1.contDiffAt
  exact ((hK.comp (f:=fun w=>(w,h.time w)) v (contDiffAt_id.prodMk h.smooth.contDiffAt)).snd).analyticAt
theorem derivative:fderiv ℝ h.height v=fderiv ℝ L.height v:=by
  let H(w:Site×ℝ):=(L.g w).2
  have hk := L.solve.self_of_nhds 0 L.pos
  have hd:DifferentiableAt ℝ H (v,0):=hk.1.differentiableAt.snd
  have hz:fderiv ℝ H (v,0) (0,1)=0:=by
    have hh:HasDerivAt (fun t:ℝ=>(v,t)) (0,1) 0:=(hasDerivAt_const (0:ℝ) v).prodMk (hasDerivAt_id' (0:ℝ))
    have he:HasDerivAt (fun s=>H (v,s)) (vert L (v,0)) 0:=hk.2.snd
    exact (hd.hasFDerivAt.comp_hasDerivAt 0 hh).unique he |>.trans (still L)
  have he(x:Site) (t:ℝ):fderiv ℝ H (v,0) (x,t)=fderiv ℝ H (v,0) (x,0):=by
    have hi: (x,t)=(x,0)+t • ((0,1):Site×ℝ):=by simp
    rw [hi,map_add,map_smul,hz,smul_zero,add_zero]
  have hall (q:Site→ℝ) (ht:q v=0) (ha:DifferentiableAt ℝ q v) (x:Site) :
      fderiv ℝ (fun w=>H (w,q w)) v x=fderiv ℝ H (v,0) (x,0):=by
    have ht': HasFDerivAt H (fderiv ℝ H (v,0)) (v,q v):=by rw [ht];exact hd.hasFDerivAt
    have hr:=ht'.comp v ((hasFDerivAt_id v).prodMk ha.hasFDerivAt)
    change fderiv ℝ (H ∘ fun w=>(id w,q w)) v x=_
    rw [hr.fderiv];exact he _ _
  apply ContinuousLinearMap.ext
  intro x
  exact (hall h.time h.base h.smooth.differentiableAt x).trans (hall L.time L.base L.reg.differentiableAt x).symm
end Turn
end Chambers.Sct.Jump.Wire
