import AscendShelfCurve261

/-! Motion backwards along the trace sheet makes the
first coefficient strictly negative at a sub-septic
quintic. The exterior positive return test persists. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open Bautin (model)
variable {x : U} {v : Site}

theorem high (h : Approach x v) (hz : Hopf.first (model h.chart) h.src=0) (h₅ : Focused.strength h.chart<5) :
    ∀ᶠ w in 𝓝 v, Focused (form w) → grade (form w)<0 → Pulse w := by
  open FourCycles.Focus.General in
  let p := h.chart
  have ht := FlatSheet.focus_trace h.focused
  have hd : D4 (mode (field (model p)) (vertex p))=0 := by simpa [Hopf.first] using hz
  have hs := h.focused.second hz h₅
  have := ht.wpos
  let P := order ht (F6 _ hd) hs.ne'
  have hP : 0<P.c := mul_pos (by positivity) hs
  obtain ⟨H⟩ := ht.sectionFlow
  obtain ⟨R,hR,hg⟩ := FourCycles.Confinement.prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  obtain ⟨r,hr,h₁⟩ := Hopf.stable_test P ht (mul_pos hP zero_lt_one) hR
  let a := fun w => (model (form w),vertex (form w))
  have hc : Tendsto a (𝓝 v) (𝓝 (model p,vertex p)) :=
    ((works h.range.left).prodMk (vertex_good h.range.left).continuousAt).tendsto
  filter_upwards [hc.eventually h₁,((Hopf.params.tendsto _).comp hc).eventually hg] with w hv hh hw hn
  have he := (evalu _ _).symm.trans hw.zero
  have hv := hv he
  simp only [mul_one,Hopf.displacement,a,model_field] at hv
  simp only [Function.comp_apply,a,FourCycles.Flow.field_coefficients,model_field] at hh
  obtain ⟨L,hL,hl⟩ := negative_test he ((trace _ _).symm.trans hw.weak)
    ((determinant _ _).symm.trans_gt hw.positive) ((grade_neg hw).mp hn) hr.1
  exact ⟨L,r,hw.zero,hw.range.1,hL.2,fun y hy =>
    hh y (by rw [abs_of_pos (hL.1.trans_le hy.1)];exact hy.2.trans_lt hr.2) hw.zero (hL.1.trans_le hy.1),hl,hv⟩

theorem grade_reg (hw : LargerSide (form v)) : AnalyticAt ℝ (fun z => grade (form z)) v := by
  have hq : 0<v.1.1 := hw.left
  have hk : 0<1-v.1.1 := sub_pos.mpr hw.right
  apply ContDiffAt.analyticAt
  simp only [grade,power,red,Params.k,Params.θ,Params.t,form];fun_prop (disch:=positivity)

def tilt (p : Params) (b : ℝ) := -rise p+(p.q*p.A-p.k)*b*scale p p.A

theorem grade_D (h : Approach x v) (b : ℝ) :
    HasDerivAt (fun t => grade (form (glide (-h.chart.direction.A) b v t))) (tilt h.chart b) 0 := by
  let p := h.chart
  let f := fun t => base (form (glide (-p.direction.A) b v t))
  let d := velocity p (-1) b
  have hf : HasDerivAt f d 0 := by
    have hv := rates h.range h.focused h.room_pos (-1) b
    rw [neg_one_mul] at hv
    exact hv
  have h₀ : f 0=base p := by simp [f,p,Approach.chart]
  have ha : HasDerivAt (fun t => (f t).1) d.1 0 := hf.fst
  have hb : HasDerivAt (fun t => (f t).2.1) d.2.1 0 := hf.snd.fst
  have hr := (((ha.const_sub 1).const_mul (p.C+(1+p.q)*p.t^2)).fun_sub hb)
  have hh := ((((ha.const_mul p.q).sub_const p.k).fun_mul hr).fun_add
    ((((ha.const_add 1).fun_pow 2).const_mul p.k).mul_const p.θ))
  change HasDerivAt (fun t => power p (f t).1 (f t).2.1) (tilt p b) 0
  apply hh.congr_deriv
  have hs := red_eq (p:=p) h.focused
  have hv := red_rate (p:=p) h.range h.focused
  unfold red at hs
  simp only [h₀,base,d,velocity,tilt,rise,Nat.reduceSub,Nat.cast_ofNat,pow_one]
  linear_combination -p.q*p.direction.A*hs-(p.q*p.A-p.k)*hv

theorem retreat (h : Approach x v) (he : grade h.chart=0) (h₅ : Focused.strength h.chart<5) :
    ∀ᶠ b in 𝓝 (0:ℝ),∀ᶠ z in 𝓝 (v,(0:ℝ)),0<z.2 → grade (form z.1)≤0 →
      Focused (form (glide (-h.chart.direction.A) b z.1 z.2)) → Pulse (glide (-h.chart.direction.A) b z.1 z.2) := by
  have hs : tilt h.chart 0<0 := by simp [tilt,rise_pos h.range h.focused he h₅]
  have hc : Continuous (tilt h.chart) := by unfold tilt;fun_prop
  filter_upwards [hc.continuousAt.eventually_mem (Iio_mem_nhds hs)] with b hb
  let F := fun z : Site × ℝ => glide (-h.chart.direction.A) b z.1 z.2
  have hf : AnalyticAt ℝ F (v,0) := regular h.range h.room_pos _ _
  have hf' : F (v,0)=v := same _ _ _
  have hd := grade_reg h.range
  have hh := high h ((grade_zero h.focused).mp he) h₅
  rw [←hf'] at hd hh
  have hv : 0<deriv (fun t => -grade (form (F (v,t)))) 0 := by
    rw [(grade_D h b).fun_neg.deriv]
    exact neg_pos.mpr hb
  filter_upwards [strict_step (hd.comp hf).neg hv,hf.continuousAt.eventually hh] with z hz hw ht hg he
  apply hw he
  have hh := hz ht
  change -grade (form (glide _ _ z.1 0))< -grade (form (F z)) at hh
  rw [same] at hh
  exact (neg_lt_neg_iff.mp hh).trans_le hg

end Chambers.Ascend.Shelf