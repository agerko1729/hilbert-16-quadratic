import WheelTrap261

/-!
# Nonperiodic trajectories on the radial graph

Every line through the origin meets the graph in at most two
points. An injective trajectory cannot repeatedly cross a cut
separating different limit points.
-/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {K : Set Plane} {x y v : Plane} {z : ℝ → Space}

def NoOrbit (f : Coeff) := ∀ z T, ¬ClosedOrbit f z T

theorem NoOrbit.inj (h : NoOrbit f) (hz : Trajectory f z) : Injective z := by
  have hn {a b : ℝ} (h₁ : a < b) (h₂ : z b = z a) : False := by
    obtain ⟨T,hT⟩ := hz.first_period (sub_pos.mpr h₁) (by simpa using hz.period_of_hit h₂ 0)
    exact h _ _ hT
  intro a b he
  rcases lt_trichotomy a b with hv|hv|hv
  · exact (hn hv he.symm).elim
  · exact hv
  · exact (hn hv he).elim

theorem up_pos (p : Plane) : 0 < (up p).2 := by rw [height]; exact inv_pos.mpr (speed_pos p)

theorem chart_cont {p : Space} (h : 0 < p.2) : ContinuousAt affine p := by
  have hp := h.ne'
  unfold affine; fun_prop

theorem affine_inj (hz : ∀ t, z t ∈ disk) (hw : ∀ t, 0 < (z t).2) (hi : Injective z) :
    Injective (affine ∘ z) := by
  intro a b he
  apply hi
  simpa [up_affine (hz a) (hw a),up_affine (hz b) (hw b)] using congrArg up he

theorem omega_sub {S : Set Space} (hS : IsClosed S) (hz : ∀ᶠ t in atTop, z t ∈ S) :
    omega z ⊆ S := by
  intro p hp
  obtain ⟨l,hl,he⟩ := mapClusterPt_iff_ultrafilter.mp hp
  exact hS.mem_of_tendsto he (hz.filter_mono hl)

theorem rim_ray (hx : x ∈ rim K) (hy : y ∈ rim K) (he : Ray x y) : y = x := by
  obtain ⟨r,hr,rfl⟩ := he
  rw [rim_eq hx hy hr,one_smul]

theorem separate (hx : x ≠ 0) (hy : y ≠ 0) (hn : ¬Ray x y) :
    ∃ v, wedge v x < 0 ∧ 0 < wedge v y := by
  rcases lt_trichotomy (wedge x y) 0 with h|h|h
  · refine ⟨-(x+y),?_,?_⟩ <;> simp [wedge] at * <;> nlinarith only [h]
  · obtain ⟨r,hr⟩ := Equator.proportional hx h
    have hs : r < 0 := by
      rcases lt_trichotomy r 0 with h|rfl|h
      · exact h
      · exact (hy (by simpa using hr)).elim
      · exact (hn ⟨r,h,hr⟩).elim
    have hh : wedge (perp x) x < 0 := by rw [wedge_flip,wedge_perp]; exact neg_neg_of_pos (sq_pos hx)
    exact ⟨perp x,hh,by rw [hr,wedge_scale₂]; exact mul_pos_of_neg_of_neg hs hh⟩
  · refine ⟨x+y,?_,?_⟩ <;> simp [wedge] at * <;> nlinarith only [h]

theorem Guard.line_finite (h : Guard f K) (hv : v ≠ 0) :
    {q ∈ rim K | wedge v q = 0}.Finite := by
  obtain ⟨a,ha,hp⟩ := h.point hv
  obtain ⟨b,hb,hq⟩ := h.point (neg_ne_zero.mpr hv)
  apply (finite_insert.mpr (finite_singleton (b • -v)) : ({a • v,b • -v} : Set Plane).Finite).subset
  rintro q ⟨hr,he⟩
  obtain ⟨r,he⟩ := Equator.proportional hv he
  rcases lt_trichotomy r 0 with ht|rfl|ht
  · right
    apply rim_ray hq hr
    exact (show Ray (-v) (b • -v) from ⟨b,hb,rfl⟩).symm.trans ⟨-r,neg_pos.mpr ht,by simpa using he⟩
  · exact (h.nonzero hr.1 (by simpa using he)).elim
  · left; exact rim_ray hp hr ((show Ray v (a • v) from ⟨a,ha,rfl⟩).symm.trans ⟨r,ht,he⟩)

theorem Guard.end_top (h : Guard f K) (hz : Solution g z) (hw : ∀ t, 0 < (z t).2)
    (hi : Injective z) (hk : ∀ t, affine (z t) ∈ rim K) :
    ∃ p ∈ fixed g, Tendsto z atTop (𝓝 p) := by
  have hsub : omega z ⊆ up '' rim K := omega_sub (h.compact_rim.image continuous_up).isClosed
    (Eventually.of_forall fun t => ⟨_,hk t,up_affine (hz.mem t) (hw t)⟩)
  have hs : (omega z).Subsingleton := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := hsub hp
    obtain ⟨y,hy,rfl⟩ := hsub hq
    by_contra he
    obtain ⟨v,h₁,h₂⟩ := separate (h.nonzero hx.1) (h.nonzero hy.1)
      (fun hv => he (congrArg up (rim_ray hx hy hv).symm))
    have hv : v ≠ 0 := by rintro rfl; simp [wedge] at h₁
    let L := wedge v ∘ affine
    have hc {s : Space} (hw : 0 < s.2) : ContinuousAt L s :=
      (wedge_cont v).continuousAt.comp (chart_cont hw)
    have hcont : Continuous (L ∘ z) :=
      continuous_iff_continuousAt.mpr fun t => (hc (hw t)).comp (hz.ode t).continuousAt
    have hfin : {t | L (z t) = 0}.Finite := by
      apply ((h.line_finite hv).preimage (affine_inj hz.mem hw hi).injOn).subset
      exact fun t ht => ⟨hk t,ht⟩
    obtain ⟨a,ha⟩ := hfin.bddAbove
    have hx' : L (up x) < 0 := by simpa [L] using h₁
    have hy' : 0 < L (up y) := by simpa [L] using h₂
    obtain ⟨b,hb,hb'⟩ := visit hp ((hc (up_pos x)).eventually_lt continuousAt_const hx') a
    obtain ⟨c,hc',hc''⟩ := visit hq (continuousAt_const.eventually_lt (hc (up_pos y)) hy') b
    obtain ⟨d,hd,hd'⟩ := intermediate_value_Icc hc'.le hcont.continuousOn
      ⟨(show L (z b) < 0 from hb').le,(show 0 < L (z c) from hc'').le⟩
    exact (hb.trans_le hd.1).not_ge (ha hd')
  obtain ⟨p,hp,he,ht⟩ := end_eq hz hs
  exact ⟨p,⟨hp,he⟩,ht⟩

theorem Guard.end_bot (h : Guard f K) (hz : Solution g z) (hw : ∀ t, 0 < (z t).2)
    (hi : Injective z) (hk : ∀ t, affine (z t) ∈ rim K) :
    ∃ p ∈ fixed g, Tendsto z atBot (𝓝 p) := by
  obtain ⟨p,hp,ht⟩ := h.end_top (reverse_solution hz) (fun t => hw _) (hi.comp neg_injective)
    (fun t => hk _)
  rw [fixed_reverse] at hp
  exact ⟨p,hp,by simpa [Function.comp_def] using ht.comp tendsto_neg_atBot_atTop⟩

end Chambers.Wheel
