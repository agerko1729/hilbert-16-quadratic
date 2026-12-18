import AscendBasinRegion261
import AscendBound261

/-! Uniform motion of the middle section coordinate, including
multiple contacts. Its level is unchanged, and an initially negative
slope stays negative on a common forward interval. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open Motion FourCycles Restoration Confinement One.Stable
open ChamberSourceVariation (ray affine)

structure Decline (D : Point → ℝ) (x y : Point) where
  path : Point × ℝ → Point
  smooth : AnalyticAt ℝ path (x,0)
  begins : ∀ᶠ w in 𝓝 x, path (w,0)=w
  level : ∀ᶠ z in 𝓝 (x,(0:ℝ)), D (path z)=D z.1
  keeps : ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0≤z.2 → col D rad z.1<0 → col D rad (path z)<0
  first : ∀ z, (path z).2.1=z.1.2.1+z.2*y.2.1
  second : ∀ z, (path z).2.2.1=z.1.2.2.1+z.2*y.2.2.1

variable {D : Point → ℝ} {x y : Point}

theorem Decline.origin (g : Decline D x y) : g.path (x,0)=x := g.begins.self_of_nhds
theorem decline (h : AnalyticAt ℝ D x) (hx : col D rad x≤0)
    (hc : col D rad x=0 → 0<col D bias x ∧
      (Q D x rad rad=0 → Q D x rad y * col D bias x - col D y x * Q D x rad bias<0)) :
    Nonempty (Decline D x y) := by
  rcases hx.eq_or_lt with h₀|h₀
  · obtain ⟨h₁,h₂⟩ := hc h₀
    obtain ⟨c,g,hg⟩ := increase (u:=-rad) (v:=y) h (by simpa [col] using h₀) h₁ (by
      intro he
      simp only [Motion.Q,map_neg,neg_apply,neg_neg] at he ⊢
      have hv := h₂ he
      simp only [Motion.Q] at hv
      linarith only [hv])
    refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_,?_⟩⟩
    · filter_upwards [g.improves h hg] with z hz ht hs
      have hv := hz ht
      simp only [col,map_neg,neg_le_neg_iff] at hv
      exact hv.trans_lt hs
    · intro z; simp [Fix.path,travel,bias,rad]
    intro z; simp [Fix.path,travel,bias,rad]
  obtain ⟨g⟩ := fix h y rad h₀.ne
  refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_,?_⟩⟩
  · have hv := (col_reg h rad).continuousAt.eventually_mem (Iio_mem_nhds h₀)
    rw [←g.origin] at hv
    filter_upwards [g.smooth.continuousAt.eventually hv] with z hz _ _
    exact hz
  · intro z; simp [Fix.path,travel,rad]
  intro z; simp [Fix.path,travel,rad]

theorem Area.mode {p : Params} {m : Plane} {r : ℝ} (h : Area p) (hc : Cross p m r)
    (ht : p.field.trace m<0) (hd : deriv (Confinement.delta p.field m) r≤0) : SinkMode p := by
  obtain ⟨G,hG,hP⟩ := hc.ray.orbit hc.zero hc.fix
  have hv : launch m r∈G∩markRay m := hG.symm ▸ mem_singleton _
  have hg := enclosed_good hc.surrounds hc.zero
  have hz := periodic_inside hP.periodic hg (horiz p) hv.1
  have hm := strong_orbit hP.periodic hc.zero (horiz p) ht.ne hz
  have ha : 0<p.α := by
    rcases Params.sign_of_upper_mark h.range hc.pos ⟨G,hm⟩ with he|he|he
    · exact he.2
    · exact (ht.ne he.1).elim
    exact (he.1.not_ge ht.le).elim
  rw [delta_eq hc.ray hc.zero,sub_nonpos] at hd
  rcases h.ne.lt_or_gt with hq|hq
  · exact .inr ⟨h.pos,h.low,hq,h.theta.le,ha⟩
  left
  rcases h.force.lt_or_gt with hh|hh
  · exact ChamberInputs.smaller_sink ⟨h.pos,hq,h.k_pos,hh,h.theta⟩ ha (h.theta.trans h.back).le
      ⟨hg,ht⟩ hc.pos hz hP hd
  exact (ChamberInputs.indefinite_sink ⟨h.pos,hh,hq,h.right⟩ (fun he => (h.high.not_ge he).elim)
    ⟨hg,ht⟩ hc.pos hm hP hd).1

theorem guided {p : Params} {a : Base → Plane} {m : Plane} {r : ℝ}
    (hp : Area p) (ha : a (base p)=m) (hs : AnalyticAt ℝ a (base p)) (hm : Cross p m r)
    (ht : p.field.trace m<0) (hd : deriv (Confinement.delta p.field m) r≤0) :
    Nonempty (Decline (gapD p a) (r,base p) (Y p)) := by
  let D := gapD p a
  have h₀ : AnalyticAt ℝ D (r,base p) := (regular_ray (fit_reg p).contDiffAt.analyticAt hs
    (by simpa [ha] using hm.ray) (by simpa [ha] using hm.zero)).1
  have eq : (fun t => D (t,base p)) = Confinement.delta p.field m := by simp [D,gapD,ha]
  have he := radial h₀.differentiableAt
  rw [eq] at he
  refine decline h₀ (he ▸ hd) ?_
  intro hc
  exact (action (hp.mode hm ht hd) ha hs hm ht (he.trans hc)).2.2

end Chambers.Ascend.Basin
