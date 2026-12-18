import AscendColumns261
import AscendBound261

/-! Uniform motion of the middle section coordinate, including
multiple contacts. Its level is unchanged, and an initially positive
slope stays positive on a common forward interval. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Motion FourCycles Restoration Confinement One.Stable
open ChamberSourceVariation (ray affine)

structure Guide (D : Point → ℝ) (x y : Point) where
  path : Point × ℝ → Point
  smooth : AnalyticAt ℝ path (x,0)
  begins : ∀ᶠ w in 𝓝 x, path (w,0)=w
  level : ∀ᶠ z in 𝓝 (x,(0:ℝ)), D (path z)=D z.1
  keeps : ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0≤z.2 → 0<col D rad z.1 → 0<col D rad (path z)
  first : ∀ z, (path z).2.1=z.1.2.1+z.2*y.2.1
  second : ∀ z, (path z).2.2.1=z.1.2.2.1+z.2*y.2.2.1

variable {D : Point → ℝ} {x y : Point}

theorem Guide.origin (g : Guide D x y) : g.path (x,0)=x := g.begins.self_of_nhds
theorem guide (h : AnalyticAt ℝ D x) (hx : 0≤col D rad x)
    (hc : col D rad x=0 → 0<col D bias x ∧
      (Q D x rad rad=0 → 0<Q D x rad y * col D bias x - col D y x * Q D x rad bias)) :
    Nonempty (Guide D x y) := by
  rcases hx.eq_or_lt with h₀|h₀
  · obtain ⟨h₁,h₂⟩ := hc h₀.symm
    obtain ⟨c,g,hg⟩ := increase h h₀.symm h₁ h₂
    refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_,?_⟩⟩
    · filter_upwards [g.improves h hg] with z hz ht hs
      exact hs.trans_le (hz ht)
    · intro z; simp [Fix.path,travel,bias,rad]
    intro z; simp [Fix.path,travel,bias,rad]
  obtain ⟨g⟩ := fix h y rad h₀.ne'
  refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_,?_⟩⟩
  · have hv := (col_reg h rad).continuousAt.eventually_mem (Ioi_mem_nhds h₀)
    rw [←g.origin] at hv
    filter_upwards [g.smooth.continuousAt.eventually hv] with z hz _ _
    exact hz
  · intro z; simp [Fix.path,travel,rad]
  intro z; simp [Fix.path,travel,rad]

theorem guided {p : Params} {a : Base → Plane} {m : Plane} {r : ℝ}
    (hp : p.saddleRange) (hq : 0<p.q) (hk : p.q<1) (hα : p.α<0)
    (hreg : 1+4*p.k*p.C<0 ∨ (p.θ<0 ∧ 0≤p.β))
    (ha : a (base p)=m) (hs : AnalyticAt ℝ a (base p)) (hm : Cross p m r)
    (hd : 0≤deriv (Confinement.delta p.field m) r) :
    Nonempty (Guide (gapD p a) (r,base p) (Y p)) := by
  let D := gapD p a
  have h₀ : AnalyticAt ℝ D (r,base p) := (regular_ray (fit_reg p).contDiffAt.analyticAt hs
    (by simpa [ha] using hm.ray) (by simpa [ha] using hm.zero)).1
  have eq : (fun t => D (t,base p)) = Confinement.delta p.field m := by simp [D,gapD,ha]
  have he := radial h₀.differentiableAt
  rw [eq] at he
  refine guide h₀ (he ▸ hd) ?_
  intro hc
  have he' : (a ∘ lane p) 0=m := by simp [ha]
  have hr : AnalyticAt ℝ (a ∘ lane p) 0 := by
    rw [←lane_zero p] at hs
    exact hs.comp (lane_reg p).contDiffAt.analyticAt
  have hv : Restoration.slice (ray p (a ∘ lane p)) 0=Confinement.delta p.field m := slice_eq he'
  have ht := ChamberSourceVariation.ray_derivatives hp.1 hq hk hα hreg hr
    (by rw [he'];exact hm.pos) (by rw [he'];exact hm.zero) (by rw [he']; exact hm.ray)
    (by rw [hv];exact sub_eq_zero.mpr hm.fix) (by rw [hv,he,hc])
  rw [←view_eq] at ht
  have H := (cols h₀.differentiableAt).2
  refine ⟨H ▸ ht.1,fun hz => ratio_view h₀ ht.1 (ht.2 ?_)⟩
  rw [view_eq,hv,←eq,radial_two h₀,hz]

end Chambers.Ascend
