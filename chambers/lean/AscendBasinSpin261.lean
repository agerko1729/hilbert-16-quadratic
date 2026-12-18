import AscendBasinTurn261

/-! A simple outward return moves strictly inwards
under increasing radial bias. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Turn
open FourCycles Confinement Motion
variable {p : Coeff} {r : ℝ} {K : Set Plane}

@[simp] theorem origin (p : Coeff) : tilted p 0=field p := by simp [tilted,Wheel.bias_zero]
theorem axis (h : (field p).T (1,0)=0) (d : ℝ) : (tilted p d).T (1,0)=0 := by
  simpa [tilted,field,Wheel.bias,Field.T,Field.quad,Poly.quad,Poly.eval] using h
theorem anchored (h : vel p 0=0) (d : ℝ) : (tilted p d).eval 0=0 := by rw [tilted_eval,h];simp

theorem drives (h : Wheel.Guard p K) (hs : Wheel.Separate p K) (hp : 0<det p 0)
    (hg : (0:Plane)∈(field p).good) (hh : (field p).T (1,0)=0)
    (hr : r∈hits (field p) 0) :
    launch 0 r∈Wheel.inner K ∧ 0<deriv (fun t => tippedGap p 0 (t,r)) 0 := by
  obtain ⟨G,hG,hP⟩ := hr.1.orbit hg.1 (sub_eq_zero.mp hr.2)
  have hx : launch 0 r∈G∩markRay 0 := hG.symm ▸ mem_singleton _
  have ha := periodic_inside hP.periodic hg hh hx.1
  have hu := h.enclosed hs hp hP.periodic ha
  have hv (u : Plane) (hm : u∈G) : 0<wedge u ((tilted p 0).eval u) := by
    rw [origin,field_eval]
    exact h.positive (hu hm) (fun he => ha.1 (he ▸ hm))
  have hz := hv _ hx.1
  have ht : 0<((tilted p 0).eval (launch 0 r)).2 := by
    apply pos_of_mul_pos_right _ hr.1.pos.le
    simpa [wedge,launch] using hz
  have hh := hP.periodic
  rw [←origin p] at hh hr hg
  exact ⟨hu hx.1,tipped_increases hh hx.1 hv ht hg.1 hr.1 (sub_eq_zero.mp hr.2)⟩

theorem track (he : vel p 0=0) (hr : r∈hits (field p) 0)
    (hs : deriv (Confinement.delta (field p) 0) r≠0) :
    ∃ a : ℝ → ℝ, AnalyticAt ℝ a 0 ∧ a 0=r ∧ (∀ᶠ t in 𝓝 0,a t∈hits (tilted p t) 0) ∧
      (0<deriv (Confinement.delta (field p) 0) r → 0<deriv (fun t => tippedGap p 0 (t,r)) 0 →
       deriv a 0<0) := by
  let D := tippedGap p 0
  have hx : HasRay (tilted p 0) 0 r := by rw [origin];exact hr.1
  obtain ⟨h,hret⟩ := tipped_regular_ray (anchored he 0) hx
  have h₀ : D (0,r)=0 := by simpa [D,tippedGap,Confinement.delta] using hr.2
  have hu : deriv (Confinement.delta (field p) 0) r=col D (0,1) (0,r) := by
    have hh := (h.differentiableAt.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r (0:ℝ)).prodMk (hasDerivAt_id' r))).deriv
    simp only [Function.comp_def,tippedGap,origin] at hh
    exact hh
  have hv : deriv (fun t => tippedGap p 0 (t,r)) 0=col D (1,0) (0,r) := by
    have hh := (h.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 r))).deriv
    exact hh
  have hs := hu ▸ hs
  obtain ⟨g⟩ := fix h (1,0) (0,1) hs
  let z := fun t => g.path ((0,r),t)
  have hz : z 0=(0,r) := g.origin
  have hj : AnalyticAt ℝ (fun t : ℝ => (((0,r):Plane),t)) 0 := analyticAt_const.prod analyticAt_id
  have ha : AnalyticAt ℝ z 0 := g.smooth.comp hj
  refine ⟨fun t => (z t).2,analyticAt_snd.comp ha,congrArg Prod.snd hz,?_,?_⟩
  · rw [←hz] at hret
    filter_upwards [ha.continuousAt.eventually hret,hj.continuousAt.eventually g.level] with t hh hl
    have heq : (z t).1=t := by simp [z,Fix.path,travel]
    change D (z t)=D (0,r) at hl
    rw [h₀] at hl
    change Confinement.delta (tilted p (z t).1) 0 (z t).2=0 at hl
    rw [heq] at hh hl
    exact ⟨hh,hl⟩
  intro hi hk
  have hdn : HasDerivAt (fun t => (z t).2) (0-(col D (1,0) (0,r)/col D (0,1) (0,r))*1) 0 := (g.velocity h hs).snd
  have hd := hdn.deriv
  change deriv (fun t => (z t).2) 0<0
  change deriv (fun t => (z t).2) 0 = _ at hd
  rw [hd]
  change 0-(col D (1,0) (0,r)/col D (0,1) (0,r))*1<0
  rw [←hu,←hv]
  exact sub_neg.mpr (mul_pos (div_pos hk hi) zero_lt_one)

end Chambers.Ascend.Basin.Turn
