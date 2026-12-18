import DuplexScene261

/-! The tangent comparison prevents the lower boundary of
the two-parameter sheet from trapping a one-root region. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Two.Crest
open FourCycles (Params)
variable {p : Params} {w : Plane} {t z : ℝ}

theorem Scene.before (g : Scene p w) (ht : t≤w.1)
    (h : ∀u∈Icc t w.1, Level g.J g.x w.1 g.L g.R u)
    (hz : z∈Icc g.L g.R) (he : radial g.J (z,t)=0) : g.J (z,t)≤w.2 := by
  have h₀ := h _ (right_mem_Icc.mpr ht)
  rcases ht.eq_or_lt with rfl|ht
  · rw [h₀.unique g.within g.stationary hz he,g.at_x]
  have hh (f : Plane → ℝ) (ha : ∀u∈Icc t w.1,AnalyticAt ℝ f (z,u) ∧ 0<time f (z,u)) :
      f (z,t)<f (z,w.1) := by
    obtain ⟨v,hv,hd⟩ := mean (f:=fun u => f (z,u)) (g:=fun u => time f (z,u))
      (fun u hu => td (ha u hu).1) le_rfl le_rfl ht
    exact sub_pos.mp (hd.symm ▸ mul_pos (sub_pos.mpr ht) (ha _ (Ioo_subset_Icc_self hv)).2)
  have hv := hh g.J (fun u hu => ⟨(h _ hu _ hz).1,(h _ hu _ hz).2.1⟩)
  have hw := hh (tangent g.J g.x) (fun u hu => ⟨smooth_tangent (h _ hu _ hz).1 _,(h _ hu _ hz).2.2.1⟩)
  simp only [tangent,he,mul_zero,sub_zero] at hw
  by_cases hk : z=g.x
  · exact hv.le.trans_eq (by rw [hk,g.at_x])
  rcases (h₀.draw.edge g.within g.stationary h₀.trend).1 z hz hk with hi|hi
  · exact (hv.trans hi).le.trans_eq g.at_x
  exact (hw.trans hi).le.trans_eq g.at_x

theorem line {g : ℝ → Coeff} (hc : Continuous g) {a b : ℝ} (h : ∀x∈uIcc a b,g x∈U) :
    JoinedIn U (g a) (g b) := by
  have hp := ((convex_Icc (𝕜:=ℝ) (min a b) (max a b)).isPathConnected
    (nonempty_Icc.mpr (min_le_max : min a b≤max a b))).image hc
  apply (hp.joinedIn _ (mem_image_of_mem _ left_mem_uIcc) _ (mem_image_of_mem _ right_mem_uIcc)).mono
  rintro _ ⟨y,hy,rfl⟩
  exact h _ hy

theorem bypass (h : Last p w) {s : ℝ} (hs : 0≤s) (ha : Hub (slide p (w.1,s))) (hb : F p (w.1,s)∈U) :
    ∀ᶠ t in 𝓝 w.1, ¬JoinedIn U (model p) (F p (t,s)) := by
  have hc : Continuous (fun t : ℝ => (t,s)) := by fun_prop
  have hd := (field_cont p).comp hc
  have hp : ∀ᶠ t in 𝓝 w.1,Hub (slide p (t,s)) ∧ F p (t,s)∈U ∧ t<deadline p :=
    (hc.continuousAt.eventually (persists ha)).and
      ((hd.continuousAt.eventually_mem (open_U.mem_nhds hb)).and (Iio_mem_nhds h.before))
  obtain ⟨a,b,hab,hg⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨u,hu,hu'⟩ := exists_between hab.2
  have hu'' : u∈Ioo a b := ⟨hab.1.trans hu,hu'⟩
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with t ht he
  have hv : (u,s)∈admitted p :=
    ⟨⟨⟨h.blocked.1.1.1.trans hu.le,(hg hu'').2.2.le⟩,hs⟩,(hg hu'').1,
      he.trans (line hd (fun y hy => (hg (ordConnected_Ioo.uIcc_subset ht hu'' hy)).2.1))⟩
  exact hu.not_ge (h.maximal _ hv)

theorem few {f g : Coeff} (h : JoinedIn U f g) (he : (field f).cycles.encard<4) :
    (field g).cycles.encard<4 := by
  have hv := mk_eq_of_joined h.joined_subtype
  have ht : (sphereOrbits f).encard = (sphereOrbits g).encard :=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp hv) mem_connectedComponent
  rw [sphere_count_eq (nonneutral h.source_mem),sphere_count_eq (nonneutral h.target_mem)] at ht
  exact ht ▸ he
end Chambers.Fence.Two.Crest