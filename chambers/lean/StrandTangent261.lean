import StrandGraph261

/-! The analytic ordinate graph is tangent to
    the vector field, including at the saddle. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

namespace Thread.Chart
variable {u:Site} {T:Thread u} (c:T.Chart)
def path (z:Trace):=T.W (z.1,c.i z)
def slope (z:Trace):=(tangent c.path z).1
theorem reg:AnalyticAt ℝ c.path (u,0):=by
  have hh:AnalyticAt ℝ T.W (u,c.i (u,0)):=by rw [c.base];exact T.analytic
  exact hh.comp (f:=fun z:Trace=>(z.1,c.i z)) (x:=(u,0)) (analyticAt_fst.prod c.analytic)
theorem value:c.path (u,0)=u.2:=by rw [path,c.base,T.start]
theorem slope_at:AnalyticAt ℝ c.slope (u,0):=((tangent_at c.reg).contDiffAt (n:=ω)).fst.analyticAt
theorem direction:∀ᶠ z in 𝓝 (u,0),∃ d:ℝ,
    (c.slope z,1)=d • tangent T.W (z.1,c.i z):=by
  have ht:Tendsto (fun z:Trace=>(z.1,c.i z)) (𝓝 (u,0)) (𝓝 (u,0)):=by
    simpa [c.base] using (continuousAt_fst.prodMk c.analytic.continuousAt).tendsto
  filter_upwards [c.reg.eventually_analyticAt,c.analytic.eventually_analyticAt,
    eventually_eventually_nhds.mpr c.right,ht.eventually T.analytic.eventually_analyticAt] with z ha hb hc hd
  have hh: HasDerivAt (fun s:ℝ=>(z.1,s)) (0,1) z.2:=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  have hd':=tangent_deriv ha.differentiableAt
  have he:HasDerivAt (fun s=>(c.path (z.1,s)).2) (tangent c.path z).2 z.2:=hd'.snd
  have ho:(tangent c.path z).2=1:=
    he.unique (((hasDerivAt_id' z.2).const_add z.1.2.2).congr_of_eventuallyEq (hh.continuousAt.eventually hc))
  have hv:=hb.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hh
  have hd'':HasDerivAt (fun t=>T.W (z.1,t)) (tangent T.W (z.1,c.i z)) (c.i z):=
    tangent_deriv hd.differentiableAt
  have hi:=hd''.scomp_of_eq z.2 hv rfl
  exact ⟨_,by rw [←ho];exact hd'.unique hi⟩
theorem initial : c.slope (u,0)=(A u).1.1:=by
  obtain ⟨d,he⟩:=c.direction.self_of_nhds
  rw [c.base,T.base] at he
  have hd:d=1:=by simpa [A,basis,axis] using congrArg Prod.snd he.symm
  rw [hd,one_smul] at he
  simpa only [Prod.fst] using congrArg Prod.fst he
theorem tangent_graph:∀ᶠ z in 𝓝 (u,0),vel z.1.1 z.1.2=0 →
    (vel z.1.1 (c.path z)).1=c.slope z*(vel z.1.1 (c.path z)).2:=by
  have ht:Tendsto (fun z:Trace=>(z.1,c.i z)) (𝓝 (u,0)) (𝓝 (u,0)):=by
    simpa [c.base] using (continuousAt_fst.prodMk c.analytic.continuousAt).tendsto
  filter_upwards [c.direction,ht.eventually T.ode] with z hd he hv
  obtain ⟨d,hd⟩:=hd
  have hx:=congrArg Prod.fst hd
  have hy:=congrArg Prod.snd hd
  change c.slope z =d*(tangent T.W (z.1,c.i z)).1 at hx
  change 1=d*(tangent T.W (z.1,c.i z)).2 at hy
  unfold path
  rw [←he hv,hx]
  change _ * (tangent T.W _).1 = d * (tangent T.W _).1 * (_ * (tangent T.W _).2)
  linear_combination (spur z.1*c.i z)*(tangent T.W (z.1,c.i z)).1*hy
end Thread.Chart
end Chambers.Strand
