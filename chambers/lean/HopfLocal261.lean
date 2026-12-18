import LocalLaunch261
import FourCycles.RegularBand

/-! Small periodic images at a weak focus. Enclosure and a bound
from the order of the signed displacement both hold in the full
coefficient space, with the equilibrium free to move. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace FourCycles.Confinement.Hopf
variable {F : Field} {a p : Plane} {G : Orbit} {n : ℕ} {ε : ℝ}

theorem inside_ball (h : F.PeriodicOrbit G) (hs : Surrounds G p)
    (hG : G ⊆ Metric.ball a ε) : p ∈ Metric.ball a ε := by
  obtain ⟨x,hn,hp,hx⟩ := launches h hs
  have h₁ := hG (hx true)
  have h₂ := hG (hx false)
  simp only [Metric.mem_ball,launch,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,Prod.fst_add,Prod.snd_add,add_zero] at h₁ h₂ ⊢
  exact ⟨⟨by linarith [h₂.1.1],by linarith [h₁.1.2]⟩,h₁.2⟩

theorem near_good (h : ZeroTrace F a) :
    ∀ᶠ d in 𝓝 (Flow.coefficients F,a),
      (Flow.field d.1).eval d.2 = 0 → d.2 ∈ (Flow.field d.1).good := by
  have hp : F.trace a ^ 2 < 4 * F.det a := by rw [h.trace]; linarith [h.det]
  have hc : Continuous (fun d : Flow.Data => (Flow.field d.1).trace d.2 ^ 2) := by
    unfold Flow.field Field.trace Poly.dx Poly.dy; fun_prop
  have hd : Continuous (fun d : Flow.Data => 4*(Flow.field d.1).det d.2) := by
    unfold Flow.field Field.det Poly.dx Poly.dy; fun_prop
  filter_upwards [(hc.continuousAt (x:=(Flow.coefficients F,a))).eventually_lt hd.continuousAt hp]
    with d hd he
  exact ⟨he,hd⟩

theorem enclosed (h : ZeroTrace F a) (hz : F.eval a = 0) :
    ∃ R > (0:ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a),
      (Flow.field d.1).eval d.2 = 0 → ∀ G, (Flow.field d.1).PeriodicOrbit G →
        G ⊆ Metric.ball d.2 R → Surrounds G d.2 := by
  have ha : a ∈ F.good := (near_good h).self_of_nhds hz
  obtain ⟨e⟩ := Retention.continuation ha
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (e.openU.mem_nhds e.memU)
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [(continuous_fst.tendsto (Flow.coefficients F,a)).eventually e.unique,
    (continuous_snd.tendsto (Flow.coefficients F,a)).eventually (Metric.ball_mem_nhds a (half_pos hr))]
    with d hd ha hz G hG hsmall
  obtain ⟨p,hp,hs,_⟩ := periodic_orbit_mark hG
  have ht := inside_ball hG hs hsmall
  have hpb : p ∈ Metric.ball a r :=
    (dist_triangle p d.2 a).trans_lt (by change dist p d.2 < r/2 at ht
                                         change dist d.2 a < r/2 at ha
                                         linarith)
  have hab := (Metric.ball_subset_ball (half_lt_self hr).le) ha
  have he : p = d.2 := ((hd _ (hsub hpb)).1 hp.1).trans ((hd _ (hsub hab)).1 hz).symm
  rwa [he] at hs

def small (F : Field) (a : Plane) (R : ℝ) :=
  {G : Orbit | F.PeriodicOrbit G ∧ G ⊆ Metric.ball a R}

theorem count (P : LyapOrder F a n) (h : ZeroTrace F a) (hz : F.eval a = 0) :
    ∃ R > (0:ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a),
      (Flow.field d.1).eval d.2 = 0 → (small (Flow.field d.1) d.2 R).encard ≤ (n/2:ℕ) := by
  classical
  obtain ⟨H⟩ := h.sectionFlow
  obtain ⟨r,hr,hr'⟩ := enclosed h hz
  obtain ⟨s,hs,hs'⟩ := two_sides H h
  obtain ⟨u,hu,hu'⟩ := uniform_count (Signed.gap_analytic H) (P.order h H)
  let R := min (min r s) u
  refine ⟨R,lt_min (lt_min hr hs) hu,?_⟩
  filter_upwards [hr',hs',hu'] with d hr' hs' hu' heq
  by_contra! hbad
  let k := n/2 + 1
  have he : (k:ℕ∞) ≤ (small (Flow.field d.1) d.2 R).encard := by
    by_cases hh : (small (Flow.field d.1) d.2 R).Finite
    · obtain ⟨m,hm⟩ := hh.exists_encard_eq_coe
      rw [hm] at hbad ⊢
      have h₁ : n/2 < m := by exact_mod_cast hbad
      exact_mod_cast (show k ≤ m by omega)
    · rw [Set.Infinite.encard_eq hh]
      exact le_top
  obtain ⟨Γ,hi,hΓ⟩ := Retention.enumerate he
  have hg (i : Fin k) := (hΓ i).1
  have hr₁ : R ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hs₁ : R ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hm (i : Fin k) := hr' heq _ (hg i) ((hΓ i).2.trans (Metric.ball_subset_ball hr₁))
  have hlaunch (i : Fin k) : ∃ x : Bool → ℝ, x false < 0 ∧ 0 < x true ∧
      ∀ j, launch d.2 (x j) ∈ Γ i ∧ Signed.gap H (d,x j) = 0 := by
    obtain ⟨x,y,hx,hy,hx',hy',h₁,h₂⟩ :=
      hs' heq _ (hg i) (hm i) ((hΓ i).2.trans (Metric.ball_subset_ball hs₁))
    exact ⟨fun j => if j then y else x,hx,hy,by rintro (_|_); exact ⟨hx',h₁⟩; exact ⟨hy',h₂⟩⟩
  choose x hneg hpos hx using hlaunch
  let v (p : Fin k × Bool) := x p.1 p.2
  have hinj : Injective v := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    change x i b = x j c at he
    have eq : i = j := hi ((hg i).eq_of_mem (hg j) (hx i b).1 (he.symm ▸ (hx j c).1))
    subst j
    cases b <;> cases c <;> first | rfl | linarith [hneg i,hpos i]
  let S := Finset.univ.image v
  have hcard : S.card = 2*k := by
    rw [show S.card = (Finset.univ : Finset (Fin k × Bool)).card from
      Finset.card_image_of_injective _ hinj]
    simp [mul_comm]
  have hb : S.card ≤ n := by
    apply hu'
    intro t hm'
    obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hm'
    have hdist := (hΓ i).2 (hx i b).1
    rw [Metric.mem_ball,launch_dist] at hdist
    exact ⟨hdist.trans_le (min_le_right _ _),(hx i b).2⟩
  unfold k at hcard
  omega

theorem birth (P : LyapOrder F a 2) (h : ZeroTrace F a) (hz : F.eval a = 0)
    (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (Flow.coefficients F,a), (Flow.field d.1).eval d.2 = 0 →
      (Flow.field d.1).trace d.2 * P.c < 0 →
        ∃ G ∈ (Flow.field d.1).hyperbolicNest d.2, G ⊆ Metric.ball d.2 ε := by
  obtain ⟨H⟩ := h.sectionFlow
  obtain ⟨R,hR,hR'⟩ := enclosed h hz
  obtain ⟨L,hL,hnear⟩ := prod_radius ((hasRay H h).and
    ((Signed.physical H).and (track H h (lt_min hR he))))
  have root : ∀ᶠ d in 𝓝 (Flow.coefficients F,a), d.2 ∈ (Flow.field d.1).good →
      (Flow.field d.1).trace d.2 * P.c < 0 → (∀ x ∈ Ioo 0 L, HasRay (Flow.field d.1) d.2 x) →
      ∃ x ∈ Ioo 0 L, SimpleRoot (delta (Flow.field d.1) d.2) x := by
    rcases lt_or_gt_of_ne P.nz with hn|hp
    · filter_upwards [P.small_source h hn hL] with d hd hg ht hh
      exact hd hg (pos_of_mul_neg_left ht hn.le) hh
    · filter_upwards [P.small_simple h hp hL] with d hd hg ht hh
      exact hd ⟨hg,neg_of_mul_neg_left ht hp.le⟩ hh
  filter_upwards [hnear,near_good h,hR',root] with d hd hg hm hroot heq ht
  have ray (x) (hx : x ∈ Ioo 0 L) := (hd x (by simpa [abs_of_pos hx.1] using hx.2)).1 heq hx.1
  obtain ⟨x,hx,he,hne⟩ := hroot (hg heq) ht ray
  have hh := (hd x (by simpa [abs_of_pos hx.1] using hx.2)).2
  have hz := hh.1 hx.1 heq
  change delta _ _ _ = _ at hz
  have hgap : Signed.gap H (d,x) = 0 := (mul_eq_zero.mp (hz.symm.trans he)).resolve_left hx.1.ne'
  obtain ⟨G,hG,hP⟩ := (ray _ hx).orbit heq (sub_eq_zero.mp he)
  have hpoint : launch d.2 x ∈ G := (hG.symm.subset (mem_singleton _)).1
  have hball := (hh.2 heq _ hP.periodic hpoint).2 ((root_iff H _ hx.1.ne').1 hgap)
  have hsur := hm heq _ hP.periodic (hball.trans (Metric.ball_subset_ball (min_le_left _ _)))
  rw [delta_eq (ray _ hx) heq,sub_ne_zero] at hne
  have hyp : (Flow.field d.1).hyperbolic G := ⟨_,_,hP,hne⟩
  exact ⟨G,⟨⟨hyperbolic_cycle hyp,heq,hsur⟩,hyp⟩,hball.trans (Metric.ball_subset_ball (min_le_right _ _))⟩

end FourCycles.Confinement.Hopf
