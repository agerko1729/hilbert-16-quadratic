import AscendBasinRestrict261

/-! Downward motion of the trace and return can be
arranged on either side of a passive wall. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles One.Stable Motion
variable {p : Params} {a : Base → Plane} {x v : ℝ}

theorem margin_shear (p : Params) (u : Point) : col (margin p) shear u=u.2.1 := by
  rw [←glide_D shear (margin_reg p).contDiffAt.analyticAt.differentiableAt]
  have he : (fun t => margin p (glide shear (u,t)))=(fun t => margin p u+t*u.2.1) := by
    funext t
    simp [margin,height,ceiling,shear,glide]
    ring
  rw [he]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const u.2.1).const_add (margin p u)).deriv

theorem slope_down (hp : Mark p) (c : Crash p v) (hs : AnalyticAt ℝ a (base p))
    (hc : Cross p (a (base p)) x) (hd : col (gapD p a) rad (x,base p)≤0) (i : Bool) :
    ∃ y : Point, y.2.1<0 ∧ signed i (speed p v y.2) ∧ col (margin p) y (x,base p)<0 ∧
      col (gapD p a) y (x,base p)<0 := by
  let D := gapD p a
  let H := margin p
  let w := (x,base p)
  let b := if i then shear else bias
  have hB : 0<col H b w := by
    cases i
    · exact (margin_deriv p w).1.symm ▸ zero_lt_one
    exact (margin_shear p w).symm ▸ hp.pos
  have h₀ : col D rad w=0 → 0<col D b w := by
    cases i
    · exact push hp hs hc
    exact pushE hp.toArea c.positive hs hc
  have hh : signed i (speed p v (-b).2) := by
    cases i <;> simp [signed,speed,b,shear,bias,sq_pos_of_pos c.low,pow_pos c.low]
  obtain ⟨d,hD⟩ : ∃ d : ℝ, -col D b w+d*col D rad w<0 := by
    rcases hd.eq_or_lt with he|he
    · exact ⟨0,by linarith only [h₀ he]⟩
    exact ⟨(col D b w-1)/col D rad w,by rw [div_mul_cancel₀ _ he.ne];linarith⟩
  let g := -b+d • rad
  have hb : g.2.1=0 := by cases i <;> simp [g,b,shear,bias,rad]
  have he : col D g w<0 := by simpa [g,col] using hD
  have hf : col H g w<0 := by
    have hh : col H rad w=0 := (margin_deriv p w).2
    unfold col at *
    simp [g,hh,hB]
  have hg : signed i (speed p v g.2) := by simpa [g,rad] using hh
  have hn : ∀ᶠ y in 𝓝 g,signed i (speed p v y.2) ∧ col H y w<0 ∧ col D y w<0 := by
    have hs : Continuous (fun y : Point => speed p v y.2) := by unfold speed;fun_prop
    have ht : ∀ᶠ y in 𝓝 g,signed i (speed p v y.2) := by
      cases i
      · exact hs.continuousAt.eventually_mem (Iio_mem_nhds hg)
      exact hs.continuousAt.eventually_mem (Ioi_mem_nhds hg)
    exact ht.and (((fderiv ℝ H w).continuous.continuousAt.eventually_mem (Iio_mem_nhds hf)).and
      ((fderiv ℝ D w).continuous.continuousAt.eventually_mem (Iio_mem_nhds he)))
  let y := fun t : ℝ => (g.1,t,g.2.2)
  have hz : y 0=g := by unfold y;rw [←hb]
  have hy : Continuous y := by unfold y;fun_prop
  rw [←hz] at hn
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and ((hy.continuousAt.eventually hn).filter_mono
    (show 𝓝[<] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))).exists
  exact ⟨y t,ht,hh⟩

theorem keep_glide (hp : Area p) (c : Crash p v) {b : Bool} {y : Point}
    (hv : signed b (speed p v y.2)) :
    ∀ᶠ z in 𝓝 ((x,base p),(0:ℝ)),0≤z.2 → side (fit p z.1.2) b → side (fit p (glide y z).2) b := by
  have hd : HasDerivAt (fun t => (glide y ((x,base p),t)).2) y.2 0 := by
    simpa [glide] using ((hasDerivAt_id' (0:ℝ)).smul_const y.2).const_add (base p)
  simpa only [Function.comp_apply,stationary] using hp.keep_side c
    (analyticAt_snd.comp (glide_reg y).contDiffAt.analyticAt) (congrArg Prod.snd (stationary y (x,base p))) hd hv

end Chambers.Ascend.Basin