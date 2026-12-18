import Solution261
import FourCycles.FlightSlope
import Mathlib.Topology.Ultrafilter

/-! Limit points of a complete disk orbit carry complete orbits of
their own. Intermediate levels between limit points are traversed
in both directions arbitrarily late. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
variable {f : Coeff} {z : ℝ → Space} {p q : Space}

def omega (z : ℝ → Space) : Set Space := {p | MapClusterPt p atTop z}

theorem travels (hz : Solution f z) (hp : p ∈ omega z) :
    ∃ x, Solution f x ∧ x 0 = p ∧ ∀ t, x t ∈ omega z := by
  obtain ⟨l,hl,hp⟩ := mapClusterPt_iff_ultrafilter.mp hp
  obtain ⟨x,hx,hx'⟩ := Solution.extract (l:=l)
    (Eventually.of_forall fun a : ℝ => hz.shift a) tendsto_const_nhds
  refine ⟨x,hx,tendsto_nhds_unique (hx' 0) (by simpa using hp),?_⟩
  intro t
  have hr : Tendsto (fun r : ℝ => t+r) (l:Filter ℝ) atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [(eventually_ge_atTop (a-t)).filter_mono hl] with r hh
    linarith
  exact MapClusterPt.of_comp hr (hx' t).mapClusterPt

theorem in_disk (hz : Solution f z) (hp : p ∈ omega z) : p ∈ disk := by
  obtain ⟨x,hx,rfl,_⟩ := travels hz hp
  exact hx.mem 0

theorem visit (hp : p ∈ omega z) {S : Set Space} (hs : S ∈ 𝓝 p) (t : ℝ) :
    ∃ r, t < r ∧ z r ∈ S :=
  ((eventually_gt_atTop t).and_frequently
    (mapClusterPt_iff_frequently.mp hp S hs)).exists

theorem crossing (hz : Solution f z) (hp : p ∈ omega z) (hq : q ∈ omega z)
    {V W : Space → ℝ} (hv : Continuous V) (hw : Continuous W)
    (hd : ∀ t, HasDerivAt (V ∘ z) (W (z t)) t) {d : ℝ} (ha : V p < d) (hb : d < V q) :
    ∃ x ∈ omega z, V x = d ∧ W x ≤ 0 := by
  let S := disk ∩ {x | V x = d ∧ W x ≤ 0}
  have hs : IsCompact S := disk_compact.inter_right
    ((isClosed_eq hv continuous_const).inter (isClosed_le hw continuous_const))
  have hf : ∃ᶠ t in atTop, z t ∈ S := by
    apply frequently_atTop.2
    intro t
    obtain ⟨a,hta,ha'⟩ := visit hq ((hv.tendsto q).eventually (eventually_gt_nhds hb)) t
    obtain ⟨b,hab,hb'⟩ := visit hp ((hv.tendsto p).eventually (eventually_lt_nhds ha)) a
    change d < V (z a) at ha'
    change V (z b) < d at hb'
    by_contra! hn
    have crossed := FourCycles.Excursion.upcross (f:=fun t => V (z t)-d) hab
      (fun t _ => ((hd t).sub_const d).differentiableAt) (by
        intro x hx he
        change 0 < deriv (fun t => (V ∘ z) t - d) x
        rw [((hd x).sub_const d).deriv]
        by_contra! hh
        exact hn x (hta.le.trans hx.1) ⟨hz.mem x,sub_eq_zero.mp he,hh⟩)
      (sub_nonneg.mpr ha'.le)
    linarith
  obtain ⟨x,hx,he⟩ := hs.exists_mapClusterPt_of_frequently hf
  exact ⟨x,he,hx.2⟩

theorem both (hz : Solution f z) (hp : p ∈ omega z) (hq : q ∈ omega z)
    {V W : Space → ℝ} (hv : Continuous V) (hw : Continuous W)
    (hd : ∀ t, HasDerivAt (V ∘ z) (W (z t)) t) (ha : V p < 0) (hb : 0 < V q)
    (hu : ∀ a ∈ omega z, ∀ b ∈ omega z, V a = 0 → V b = 0 → a = b) :
    ∃ x ∈ omega z, V x = 0 ∧ W x = 0 := by
  obtain ⟨a,ha',ea,da⟩ := crossing hz hp hq hv hw hd ha hb
  obtain ⟨b,hb',eb,db⟩ := crossing hz hq hp hv.neg hw.neg (fun t => (hd t).neg)
    (neg_neg_of_pos hb) (neg_pos.mpr ha)
  have he := hu a ha' b hb' ea (neg_eq_zero.mp eb)
  subst b
  exact ⟨a,ha',ea,le_antisymm da (neg_nonpos.mp db)⟩

theorem end_eq (hz : Solution f z) (h : (omega z).Subsingleton) :
    ∃ p ∈ disk, compact f p = 0 ∧ Tendsto z atTop (𝓝 p) := by
  obtain ⟨p,hp,hp'⟩ := disk_compact.exists_mapClusterPt_of_frequently
    (l:=atTop) (Eventually.of_forall hz.mem).frequently
  obtain ⟨y,hy,_,hy'⟩ := travels hz hp'
  have e : y = fun _ => p := funext fun t => h (hy' t) hp'
  rw [e] at hy
  exact ⟨p,hp,(hy.ode 0).unique (hasDerivAt_const _ _),
    disk_compact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hz.mem)
      (fun _ _ hq => h hq hp')⟩

end Chambers.Limit
