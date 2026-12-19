import DeltaLoop261
import DeltaUniform261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
open FourCycles (Params)
open ChamberPressure (Branch)
variable {p:Params} {σ:ℝ}
open Sct.Jump (Site decode)
open Sct.Jump.Fade (tower start)
open Dock (baseC ocean Chart Label)
open Bautin (model)
variable {a δ q C A:ℝ} {f:Coeff}
theorem cover (hd:0<δ) (hq:q∈Ioo (-1/2) 0) (hc:baseC q+δ≤C) (A:ℝ):
    ∃ y∈Icc 0 1,screen δ (1/A) (q,y)=scale (ocean q C A) (ratio (ocean q C A)):=by
  have hg:=add_pos (Dock.lower_pos hq.1 hq.2) hd
  have hu:=Real.sqrt_pos.mpr hg
  have hv:=Real.sqrt_pos.mpr (hg.trans_le hc)
  refine ⟨Real.sqrt (baseC q+δ)/Real.sqrt C,⟨(div_pos hu hv).le,(div_le_one hv).mpr (Real.sqrt_le_sqrt hc)⟩,?_⟩
  have hh:Real.sqrt (baseC q+δ)/Real.sqrt C/Real.sqrt (baseC q+δ)=1/Real.sqrt C:=by field_simp
  change ((-q,_),1/A)=((-q,1/Real.sqrt C),1/A)
  rw [hh]
def tube (a b δ A:ℝ):Prop:=∀ q∈Icc a b,∀ C,baseC q+δ≤C →
    Chart ((q,C),A) ∧ ∀ f,Label f (ocean q C A) → ¬circuit (model (ocean q C A))
theorem wide (hd:0<δ) (h:Icc a b⊆Ioo (-1/2) 0):
    ∀ᶠ A in atTop,tube a b δ A:=by
  have hc:ContinuousOn start (Icc a b):=by
    intro q hq
    have hp:1+2*q≠0:=ne_of_gt (by linarith only [(h hq).1])
    apply ContinuousAt.continuousWithinAt
    unfold start;fun_prop (disch:=assumption)
  obtain ⟨J,hJ⟩:=(isCompact_Icc.image_of_continuousOn hc).bddAbove
  have ht:Tendsto (fun x:ℝ=>1/x) atTop (𝓝 0):=by simpa only [one_div] using tendsto_inv_atTop_zero (𝕜:=ℝ)
  filter_upwards [eventually_gt_atTop J,ht.eventually (ban hd h)] with A hA he q hq C hc
  have hx:=h hq
  have hp:Chart ((q,C),A):=⟨hx.1,hx.2,(lt_add_of_pos_right _ hd).trans_le hc,
    (hJ (mem_image_of_mem _ hq)).trans_lt hA⟩
  refine ⟨hp,fun f hf hk=>?_⟩
  obtain ⟨l,u,hk⟩:=loop hp.dock hf hk
  obtain ⟨y,hy,hr⟩:=cover hd hx hc A
  exact he (q,y) ⟨hq,hy⟩ (one_div_pos.mpr hp.pos) l u (hr.symm ▸ hk)

theorem flow {Y:Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {V:Y→Site} (hc:Continuous V)
    (h:∀ y,Dock (decode (V y))) (hk:∀ y,Label f (decode (V y)) → ¬circuit (model (decode (V y))))
    {i:Y} (hi:Label f (decode (V i))) (j:Y):Label f (decode (V j)):=by
  let S: Set Y:={y|Label f (decode (V y))}
  have ho:IsOpen S:=by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact ((hc.tendsto y).eventually ((h y).nearby hy (hk y hy))).mono fun z hz=>hz (h z)
  have hs:IsClosed S:=by
    apply isClosed_of_closure_subset
    intro y hy
    exact Dock.Label.limit hc.continuousAt (h y) (mem_closure_iff_frequently.mp hy)
  have he:S=univ:=IsClopen.eq_univ ⟨hs,ho⟩ ⟨i,hi⟩
  exact show j∈S from he.symm ▸ mem_univ j
end Chambers.Jetty.Triangle