import AscendPullCone261

/-! Uniformly increasing the damping root while
opening the slope. The velocity remains in the strict
saddle comparison cone along nearby paths. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.Variation (κ)
open Motion
open Joint (pivot)
variable {p : Params} {x : Point} {D : Point → ℝ}

theorem along {f : Point × ℝ → Base} {z : Point × ℝ} (h : AnalyticAt ℝ f z) :
    HasDerivAt (fun t => f (z.1,t)) (fderiv ℝ f z (0,1)) z.2 :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)) rfl

theorem keep_forward {f : Point × ℝ → Base} {d : Base} (h : AnalyticAt ℝ f (x,0))
    (h₀ : f (x,0)=base p) (hp : LargerSide p) (hv : forward p d)
    (hr : HasDerivAt (fun t => f (x,t)) d 0) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∃ d, HasDerivAt (fun t => f (z.1,t)) d z.2 ∧ forward (fit p (f z)) d := by
  have hc : ContinuousAt (fun z => fderiv ℝ f z (0,1)) (x,0) :=
    ((h.contDiffAt (n:=2)).fderiv_right (m:=1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have ht := (h.continuousAt.prodMk hc).tendsto
  rw [h₀,(along h).unique hr] at ht
  filter_upwards [h.eventually_analyticAt,ht.eventually (forward_near hp hv)] with z hz hh
  exact ⟨_,along hz,hh⟩

theorem pivot_second (hp : LargerSide p) (hk : κ p<0) {s : ℝ} (hs : p.q^2/p.A<s) :
    (Y p).2.2.1≤(pivot p s).2.2.1 := by
  have ha := hp.pos
  have he : max (2*p.q-1) 0≤p.q^2 := max_le (by nlinarith only [sq_nonneg (1-p.q)]) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right he ha.le).trans hs.le) (neg_nonneg.mpr hk.le)
  have hv : -κ p*(max (2*p.q-1) 0/p.A)=max (2*p.q-1) 0*p.R p.A/p.A^2 := by
    unfold κ;field_simp
  rw [hv] at hh
  simp [Y,pivot,Joint.pure,shear,bias]
  linarith only [hh]

structure Riser (p : Params) (D : Point → ℝ) (x : Point) where
  path : Point × ℝ → Point
  smooth : AnalyticAt ℝ path (x,0)
  begins : ∀ᶠ w in 𝓝 x, path (w,0)=w
  level : ∀ᶠ z in 𝓝 (x,(0:ℝ)), D (path z)=D z.1
  keeps : ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0≤z.2 → 0<col D rad z.1 → 0<col D rad (path z)
  first : ∀ z, (path z).2.1=z.1.2.1+z.2*p.direction.A
  second : ∀ z, 0≤z.2 → z.1.2.2.1+z.2*(Y p).2.2.1≤(path z).2.2.1
  moves : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∃ d, HasDerivAt (fun t => (path (z.1,t)).2) d z.2 ∧
    forward (fit p (path z).2) d

theorem Riser.origin (g : Riser p D x) : g.path (x,0)=x := g.begins.self_of_nhds

theorem rising {s : ℝ} (hx : x.2=base p) (h : AnalyticAt ℝ D x) (hp : LargerSide p)
    (hA : 0<p.direction.A) (hk : κ p<0) (hs : p.q^2/p.A<s)
    (ht : col D rad x=0) (hb : 0<col D bias x) (hv : 0<col D (pivot p s) x)
    (hq : 0<Q D x rad (pivot p s)*col D bias x-col D (pivot p s) x*Q D x rad bias) :
    Nonempty (Riser p D x) := by
  obtain ⟨c,g,hg⟩ := increase h ht hb (fun _ => hq)
  refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_,?_,?_⟩⟩
  · filter_upwards [g.improves h hg] with z hz ht hs
    exact hs.trans_le (hz ht)
  · intro z; simp [Fix.path,travel,pivot,Joint.pure,bias,rad,shear]
  · intro z hz
    have hh := mul_le_mul_of_nonneg_left (pivot_second hp hk hs) hz
    simpa [Fix.path,travel,bias,rad] using hh
  have he : col D (pivot p s+c • rad) x=col D (pivot p s) x := by
    unfold col at ht ⊢
    rw [map_add,map_smul,ht,smul_zero,add_zero]
  have hd := pivot_forward (c:=c) hp hA hk hs (div_pos (he.trans_gt hv) hb)
  have ho : (g.path (x,0)).2=base p := by rw [g.origin,hx]
  exact keep_forward (analyticAt_snd.comp g.smooth) ho hp hd (g.velocity h hb.ne').snd

end Chambers.Ascend