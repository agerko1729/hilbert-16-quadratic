import AscendSinkStack261
import AscendRise261

/-! At every multiple return of an attracting
mark in the low-index charts, the level and slope
unfold independently, including at negative index. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open Motion FourCycles Restoration Confinement One.Stable
open ChamberSourceVariation (ray affine)
variable {D : Point → ℝ} {x : ℝ} {p : Params}

theorem sink_ratio (h : AnalyticAt ℝ D (x,base p)) (hb : 0<Db (D ∘ view p) x)
    (ht : deriv (ratio (D ∘ view p)) x<0) :
    Q D (x,base p) rad (Y p) * col D bias (x,base p) -
       col D (Y p) (x,base p) * Q D (x,base p) rad bias<0 := by
  have hc : ContinuousAt (fun t => (t,base p)) x := by fun_prop
  have he : ratio (D ∘ view p) =ᶠ[𝓝 x]
      (fun t => col D (Y p) (t,base p) / col D bias (t,base p)) := by
    filter_upwards [hc.eventually h.eventually_analyticAt] with y hy
    obtain ⟨ha,hb⟩ := cols hy.differentiableAt
    exact congrArg₂ (· / ·) ha hb
  rw [he.deriv_eq] at ht
  rw [(cols h.differentiableAt).2] at hb
  have hd (v : Point) : HasDerivAt (fun t => col D v (t,base p)) (Q D (x,base p) rad v) x :=
    col_D h ((hasDerivAt_id x).prodMk (hasDerivAt_const x (base p))) rfl
  rw [((hd (Y p)).fun_div (hd bias) hb.ne').deriv] at ht
  exact neg_of_div_neg_left ht (sq_nonneg _)


theorem action {a : Base → Plane} {m : Plane} {r : ℝ}
    (hp : SinkMode p) (ha : a (base p)=m) (hs : AnalyticAt ℝ a (base p))
    (hm : Cross p m r) (htr : p.field.trace m<0)
    (hd : deriv (Confinement.delta p.field m) r=0) :
    let D := gapD p a
    let x := (r,base p)
    AnalyticAt ℝ D x ∧ col D rad x=0 ∧ 0<col D bias x ∧
      (Q D x rad rad=0 → Q D x rad (Y p) * col D bias x - col D (Y p) x * Q D x rad bias<0) := by
  let D := gapD p a
  have h₀ : AnalyticAt ℝ D (r,base p) := (regular_ray (fit_reg p).contDiffAt.analyticAt hs
    (by simpa [ha] using hm.ray) (by simpa [ha] using hm.zero)).1
  have eq : (fun t => D (t,base p)) = Confinement.delta p.field m := by simp [D,gapD,ha]
  have he := radial h₀.differentiableAt
  rw [eq] at he
  have hc : col D rad (r,base p)=0 := he.symm.trans hd
  have he' : (a ∘ lane p) 0=m := by simp [ha]
  have hr : AnalyticAt ℝ (a ∘ lane p) 0 := by
    rw [←lane_zero p] at hs
    exact hs.comp (lane_reg p).contDiffAt.analyticAt
  have hv : Restoration.slice (ray p (a ∘ lane p)) 0=Confinement.delta p.field m := slice_eq he'
  have ht := hp.derivatives hr
    (by rw [he'];exact hm.pos) (by rw [he'];exact ⟨enclosed_good hm.surrounds hm.zero,htr⟩) (by rw [he']; exact hm.ray)
    (by rw [hv];exact sub_eq_zero.mpr hm.fix) (by rw [hv,he,hc])
  rw [←view_eq] at ht
  have H := (cols h₀.differentiableAt).2
  refine ⟨h₀,hc,H ▸ ht.1,fun hz => sink_ratio h₀ ht.1 (ht.2 ?_)⟩
  rw [view_eq,hv,←eq,radial_two h₀,hz]


theorem changes {x v : Point} (h : AnalyticAt ℝ D x) (hr : col D rad x=0) (hb : 0<col D bias x)
    (he : Q D x rad rad=0 → Q D x rad v*col D bias x-col D v x*Q D x rad bias<0) :
    (∃ᶠ z in 𝓝 x,D z=D x ∧ col D rad z<0) ∧ (∃ᶠ z in 𝓝 x,D z=D x ∧ 0<col D rad z) := by
  obtain ⟨c,g,hd⟩ := increase (v:=-v) h hr hb (by
    intro hz
    have hv := he hz
    simp only [col,Motion.Q,map_neg] at hv ⊢
    linarith only [hv])
  let f := fun t => g.path (x,t)
  have h₀ : f 0=x := g.origin
  have ht : Tendsto (fun t : ℝ => (x,t)) (𝓝 0) (𝓝 (x,0)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have hf : Tendsto f (𝓝 0) (𝓝 x) := by
    have ha := g.smooth.continuousAt.tendsto.comp ht
    rw [g.origin] at ha;exact ha
  have hz := eventually_nhdsWithin_sign_eq_of_deriv_pos hd (by rw [g.origin,hr])
  constructor
  · apply frequently_iff.mpr
    intro V hV
    obtain ⟨t,h₁,h₂,h₃,h₄⟩ := (eventually_mem_nhdsWithin.and
      (((hf.eventually hV).and ((ht.eventually g.level).and hz)).filter_mono
        (show 𝓝[<] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
    exact ⟨_,h₂,h₃,sign_eq_neg_one_iff.mp (h₄.trans (sign_neg (sub_neg.mpr h₁)))⟩
  apply frequently_iff.mpr
  intro V hV
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := (eventually_mem_nhdsWithin.and
    (((hf.eventually hV).and ((ht.eventually g.level).and hz)).filter_mono
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  exact ⟨_,h₂,h₃,sign_eq_one_iff.mp (h₄.trans (sign_pos (sub_pos.mpr h₁)))⟩

end Chambers.Ascend.Basin