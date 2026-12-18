import AscendEachEdge261
import AscendEachTurn261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

open scoped ContDiff
namespace Glow
open FlatSheet.Mark (pivot)
variable (b : FlatSheet.Mark p) (H : Signed (field (model p)) (vertex p))
def vector (p : Params) : Point := (0,coast p.A)

theorem bias_pos : 0<col (b.scaled H) bias (pivot p) := by
  change 0<col (b.scaled H) (0,(0,0,1)) (pivot p)
  rw [at_zero];simpa [buoy] using positive b H
theorem vector_zero : col (b.scaled H) (vector p) (pivot p)=0 := by
  rw [vector,at_zero];simp [buoy,coast]

abbrev Pin := Fix (b.scaled H) (pivot p) (vector p) bias
theorem pin : Nonempty (Pin b H) :=
  Motion.fix (b.scaled_smooth H) _ _ (bias_pos b H).ne'

namespace Pin
variable {b H} (u : Pin b H)
def traceP (z : Point × ℝ) := (u.path z).2
theorem smooth : AnalyticAt ℝ u.traceP (pivot p,0) := analyticAt_snd.comp (Motion.Fix.smooth u)
theorem begins : u.traceP (pivot p,0)=base p := congrArg Prod.snd u.origin
theorem tendsto : Tendsto u.traceP (𝓝 (pivot p,0)) (𝓝 (base p)) :=
  u.begins ▸ u.smooth.continuousAt.tendsto
theorem rate : HasDerivAt (fun t=>u.traceP (pivot p,t)) (coast p.A) 0 := by
  have hv := u.velocity (b.scaled_smooth H) (bias_pos b H).ne'
  rw [vector_zero,zero_div,zero_smul,sub_zero] at hv
  exact hv.snd
theorem radius (z : Point × ℝ) : (u.path z).1=z.1.1 := by
  simp [Motion.Fix.path,travel,vector,bias]
theorem pinned (z : Point × ℝ) : u.path z=(z.1.1,u.traceP z) := Prod.ext (u.radius z) rfl
theorem ordinate (z : Point × ℝ) : (u.traceP z).1=z.1.2.1 := by
  simp [traceP,Motion.Fix.path,travel,vector,bias,coast]
theorem tilt (z : Point × ℝ) : (u.traceP z).2.1=z.1.2.2.1+z.2 := by
  simp [traceP,Motion.Fix.path,travel,vector,bias,coast]

theorem speed (h : Alert x p) : ∀ᶠz in 𝓝 (pivot p,(0:ℝ)),
    ∃d, HasDerivAt (fun t=>u.traceP (z.1,t)) d z.2 ∧ Gain (fit p (u.traceP z)) d := by
  let j := fun z=>(u.traceP z).2.2
  have hc : AnalyticAt ℝ j (pivot p,0) := (analyticAt_snd.comp analyticAt_snd).comp u.smooth
  have hd : HasDerivAt (fun t=>j (pivot p,t)) (-p.A) 0 := u.rate.snd.snd
  have hp : 0<deriv (fun t=>(-j) (pivot p,t)) 0 := by
    change 0<deriv (fun t=> -j (pivot p,t)) 0
    rw [hd.fun_neg.deriv,neg_neg];exact b.range.pos
  filter_upwards [spread hc.neg hp,u.tendsto.eventually h.support,
    u.tendsto.eventually (bridge b h).frame] with z hz hh hy
  have ha := Shelf.advance hy.region hh.room
  let a := deriv (fun t=>(-j) (z.1,t)) z.2
  have hc : HasDerivAt (fun t=>j (z.1,t)) (-a) z.2 := by
    simpa only [a,Pi.neg_apply,neg_neg] using (differentiableAt_of_deriv_ne_zero hz.ne').hasDerivAt.fun_neg
  have h₁ : HasDerivAt (fun t=>(u.traceP (z.1,t)).1) 0 z.2 := by
    simp only [u.ordinate];exact hasDerivAt_const _ _
  have h₂ : HasDerivAt (fun t=>(u.traceP (z.1,t)).2.1) 1 z.2 := by
    simp only [u.tilt];exact (hasDerivAt_id' _).const_add _
  refine ⟨coast a,h₁.prodMk (h₂.prodMk hc),?_⟩
  simpa only [Gain,coast,zero_mul,mul_one,mul_neg,neg_neg_iff_pos] using And.intro ha (mul_pos ha hz)

theorem depress (hz : Shelf.grade p=0) :
    ∀ᶠz in 𝓝 ((pivot p,(0:ℝ)),(0:ℝ)),0<z.1.2 →
      T b H (z.2,u.traceP z.1)<T b H (z.2,z.1.1.2) := by
  let q := (pivot p,(0:ℝ))
  let N := fun w : (Point × ℝ) × ℝ => (w.1.2,u.traceP (w.1.1,w.2))
  have he : N (q,0)=pivot p := Prod.ext rfl u.begins
  have hc : AnalyticAt ℝ N (q,0) := (analyticAt_snd.comp analyticAt_fst).prod (u.smooth.comp (f:=fun w : (Point × ℝ) × ℝ=>(w.1.1,w.2)) (x:=(q,0))
    ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd))
  have ht := T_reg b H
  have hd := (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 (0:ℝ)).prodMk u.rate) he.symm
  rw [←he] at ht
  have hh := less (ht.comp _ hc.contDiffAt) (hd.deriv.trans_lt (turn b H hz))
  have hk : ContinuousAt (fun z : (Point × ℝ) × ℝ=>((z.1.1,z.2),z.1.2)) (q,0) := by fun_prop
  filter_upwards [hk.eventually hh,((continuousAt_fst (p:=(q,0))).fst).eventually (Motion.Fix.begins u)]
    with z hZ hs ht
  simpa only [Function.comp_apply,N,traceP,hs] using hZ ht
end Pin
end Glow

end Chambers.Ascend.Duets.OneEach
