import CoveGraph261

/-! Compact parametrization of a path through
    the two infinite-time saddle ends. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
namespace Graph
variable {s t b:ℝ} {f:ℝ→ℝ}
def whereAt (s t a:ℝ):=(if a<0 then s+1 else t-1)+a⁻¹
def jump (s t:ℝ) (f:ℝ→ℝ) (b a:ℝ):=if a=0 then b else f (whereAt s t a)
@[simp] theorem start:jump s t f b (-1)=f s:=by simp [jump,whereAt]
@[simp] theorem finish:jump s t f b 1=f t:=by norm_num [jump,whereAt]
@[simp] theorem middle:jump s t f b 0=b:=by simp [jump]
theorem elsewhere {a:ℝ} (ha:a≠0):jump s t f b=ᶠ[𝓝 a] f ∘ whereAt s t:=
  (eventually_ne_nhds ha).mono fun _ h=>ite_eq_right h
theorem moving {a:ℝ} (ha:a≠0):HasDerivAt (whereAt s t) (-(a^2)⁻¹) a:=by
  have he:HasDerivAt (fun u:ℝ=>u⁻¹) (-(a^2)⁻¹) a:=(hasDerivAt_inv ha)
  rcases lt_or_gt_of_ne ha with h|h
  · refine (he.const_add (s+1)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with t ht;unfold whereAt;rw [ite_eq_left ht]
  refine (he.const_add (t-1)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds h] with t ht;unfold whereAt;rw [ite_eq_right ht.not_gt]
theorem location {u:ℝ} (hu:u∈Ioo (-1) 1) (hn:u≠0):whereAt s t u<s ∨ t<whereAt s t u:=by
  rcases lt_or_gt_of_ne hn with h|h
  · left;rw [whereAt,ite_eq_left h]
    have he:u⁻¹< -1:=by rw [←one_div,div_lt_iff_of_neg h];linarith only [hu.1]
    linarith
  right;rw [whereAt,ite_eq_right h.not_gt]
  have he:1<u⁻¹:=by rw [←one_div,lt_div_iff₀ h];linarith only [hu.2]
  linarith
theorem continuous_jump (hc:Continuous f) (hl:Tendsto f atBot (𝓝 b)) (hr:Tendsto f atTop (𝓝 b)):
    Continuous (jump s t f b):=by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl|hn
  swap;exact (hc.continuousAt.comp (moving hn).continuousAt).congr_of_eventuallyEq (elsewhere hn)
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · have he:Tendsto (fun a:ℝ=>s+1+a⁻¹) (𝓝[<] 0) atBot:=tendsto_const_nhds.add_atBot tendsto_inv_nhdsLT_zero
    unfold ContinuousWithinAt;rw [middle]
    refine (hl.comp he).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    change a<0 at ha
    simp [jump,whereAt,ha.ne,ha]
  have he:Tendsto (fun a:ℝ=>t-1+a⁻¹) (𝓝[>] 0) atTop:=tendsto_const_nhds.add_atTop tendsto_inv_nhdsGT_zero
  unfold ContinuousWithinAt;rw [middle]
  refine (hr.comp he).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  change 0<a at ha
  simp [jump,whereAt,ha.ne',ha.not_gt]
theorem carry {x y:ℝ→ℝ} {u d ρ k B:ℝ} (hu:u≠0)
    (hd:step ρ k x y (whereAt s t u) d):step ρ k (jump s t x B) (jump s t y b) u (d*(-(u^2)⁻¹)):=by
  have he:=moving (s:=s) (t:=t) hu
  refine ⟨(hd.1.comp _ he).congr_of_eventuallyEq (elsewhere hu),?_⟩
  have hc:(ChamberAffineSmall.H ρ ∘ jump s t y b)=ᶠ[𝓝 u] (ChamberAffineSmall.H ρ ∘ y) ∘ whereAt s t:=
    (elsewhere (s:=s) (t:=t) (f:=y) (b:=b) hu).mono fun _ h=>congrArg (ChamberAffineSmall.H ρ) h
  refine ((hd.2.comp _ he).congr_of_eventuallyEq hc).congr_deriv ?_
  simp [jump,hu,mul_assoc]
end Graph
end Chambers.Sct.Jump.Shoal.Cove
