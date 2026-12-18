import TrioChoose261
import TrioEnd261

/-! Increasing both traces up to the first alignment while
the off-axis sink remains nonfocal. -/
open Set
noncomputable section
namespace Chambers
open Chambers.Affine Wheel

theorem three_finite {f : Coeff} (hi : ¬badInfinity f) (ha : ¬badFinite f) (ht : angularTag f = 1)
    {p q r : Plane} (hp : p ∈ zeros f) (hq : q ∈ zeros f) (hr : r ∈ zeros f)
    (h1 : p ≠ q) (h2 : q ≠ r) (h3 : p ≠ r) (N : Network f) : N.Interior := by
  by_contra hn
  obtain ⟨u,v,a,b,h⟩ := Network.antipodal hi (fun p hp he => ha ⟨p,hp,.inl he⟩) ht hn
  rw [h.pair] at hp hq hr
  simp only [mem_insert_iff,mem_singleton_iff] at hp hq hr
  grind

namespace Twin.Pair
open Duet (L R)
open AlignTrio
variable (a : Pair) {t y e : ℝ}
def off (y : ℝ) := a.form (a.charge y)
def T (y : ℝ) := tr (a.off y) (a.point y)
theorem point_left (hy : a.Deep y) : a.point y ≠ L :=
  fun he => hy.1.ne' (congrArg Prod.snd he)
theorem point_right (hy : a.Deep y) : a.point y ≠ R :=
  fun he => hy.1.ne' (congrArg Prod.snd he)
theorem point_mem (hy : a.Deep y) : a.point y ∈ zeros (a.off y) := (a.pt_root hy.1.ne').mpr rfl
theorem left (e : ℝ) : L ∈ zeros (a.form e) := a.root (by norm_num)
theorem right (e : ℝ) : R ∈ zeros (a.form e) := a.root (by norm_num)

theorem correct (h : a.Good) (hy : a.Deep y) (he : |a.β| < a.charge y) (ht : a.T y < 0) :
    Correct (a.off y) L (a.point y) ∧ Correct (a.off y) R (a.point y) := by
  have hs : a.point y ∈ Zeros.sinks (a.off y) := ⟨a.point_mem hy,a.pt_index h hy,ht⟩
  exact ⟨⟨⟨a.left _,a.regular_axis h (by norm_num),a.source he (by norm_num)⟩,hs⟩,
    ⟨⟨a.right _,a.regular_axis h (by norm_num),a.source he (by norm_num)⟩,hs⟩⟩

theorem positive (h : a.Good) (hy : a.Deep y) {p : Plane} (hp : vel (a.off y) p = 0)
    (hd : 0 ≤ det (a.off y) p) : p = L ∨ p = R ∨ p = a.point y := by
  by_cases he : p.2 = 0
  · rcases sq_eq_one_iff.mp (a.axis h hp he) with ha|ha
    · exact .inr (.inl (Prod.ext ha he))
    exact .inl (Prod.ext ha he)
  exact .inr (.inr (a.unique_mark h hy hp he hd))

theorem mixed_hyper (h : a.Good) (hy : a.Deep y) (he : |a.β| < a.charge y) (ht : a.T y < 0) :
    ¬badFinite (a.off y) := by
  obtain ⟨hp,hq⟩ := a.correct h hy he ht
  rintro ⟨p,hh,hd|⟨hd,hs⟩⟩
  · rcases a.positive h hy hh hd.ge with rfl|rfl|rfl
    · exact hp.1.2.1.ne' hd
    · exact hq.1.2.1.ne' hd
    exact hp.2.2.1.ne' hd
  rcases a.positive h hy hh hd.le with rfl|rfl|rfl
  · exact hp.1.2.2.ne' hs
  · exact hq.1.2.2.ne' hs
  exact hp.2.2.2.ne hs

theorem sink_node (hy : a.Deep y) (hh : a.angles y ≤ 0) : 4*det (a.off y) (a.point y) ≤ (a.T y)^2 := by
  rw [a.angles_eq y (a.charge y)] at hh
  exact between (a.point_mem hy) (a.left _) (a.right _) (a.point_left hy) (a.point_right hy) hh

theorem charge_cont (hy : y ≠ 0) : ContinuousAt a.charge y := by
  unfold charge; fun_prop (disch := assumption)

theorem stay (h : a.Good) (hy : a.Deep y) (ht : y ≤ t) (hs : a.T y < 0)
    (ha : ∀ u ∈ Icc y t, a.angles u ≤ 0) : a.T t < 0 := by
  by_contra! he
  have hc : ContinuousOn a.T (Icc y t) := by
    intro x hx
    have hh : ContinuousAt a.off x := a.cont.continuousAt.comp (a.charge_cont (hy.1.trans_le hx.1).ne')
    exact (Zeros.tr_continuous.continuousAt.comp (hh.prodMk
      (show ContinuousAt a.point x by unfold point; fun_prop))).continuousWithinAt
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht hc ⟨hs.le,he⟩
  have hh := a.lift h hy hu.1
  have hv := a.sink_node hh (ha u hu)
  rw [he] at hv
  have hr : 0 < det (a.off u) (a.point u) := a.pt_index h hh
  linarith only [hv,hr]

theorem reach_mark (h : a.Good) (hm : a.μ ≠ 0) (hy : a.Deep y) (he : |a.β| < a.charge y)
    (hs : a.T y < 0) (hf : a.off y ∈ U) (ho : NoOrbit (a.off y)) (ht : angularTag (a.off y) = 1) :
    Reached (a.off y) := by
  obtain ⟨hp,hq⟩ := a.correct h hy he hs
  rcases le_or_gt 0 (a.angles y) with ha|ha
  · rw [a.angles_eq y (a.charge y)] at ha
    exact together hf ho ht hp hq (fun p hp => a.positive h hy hp.1 hp.2.le) ha
  obtain ⟨t,hyt,heq,hh⟩ := a.end_between h hm hy ha
  have hi : ¬badInfinity (a.off y) := fun h => no_event hf (.inr (.inl h))
  have hmem (u : ℝ) (hu : u ∈ Icc y t) : a.off u ∈ U := by
    rcases hu.1.eq_or_lt with rfl|hlu
    · exact hf
    have hu' := a.lift h hy hlu.le
    have hch := a.higher h hy hlu
    have he' := he.trans hch
    have hT := a.stay h hy hlu.le hs (fun v hv => hh v ⟨hv.1,hv.2.trans hu.2⟩)
    have ha := a.mixed_hyper h hu' he' hT
    have hb : ¬badInfinity (a.off u) := by
      rw [infinity_regular_iff] at hi ⊢
      constructor
      · intro p hp he
        apply hi.1 _ hp
        simpa [off,form,hom] using he
      exact (a.delta_eq _ _).trans_ne hi.2
    have hang : angularTag (a.off u) = 1 := by simpa [angularTag,off,form] using ht
    have hi' := three_finite hb ha hang (a.left _) (a.right _) (a.point_mem hu')
      (by norm_num [L,R]) (a.point_right hu').symm (a.point_left hu').symm
    refine (a.increase h hm he hf ho hch hb ha ?_ hi').1
    intro p hp hfocus
    have hD : 0 < det (a.off u) p := by
      unfold off; linarith only [hfocus,sq_nonneg (tr (a.form (a.charge u)) p)]
    rcases a.positive h hu' hp hD.le with rfl|rfl|rfl
    · rfl
    · rfl
    exact (hfocus.not_ge (a.sink_node hu' (hh u hu))).elim
  have hc : ContinuousOn a.charge (Icc y t) := fun x hx =>
    (a.charge_cont (hy.1.trans_le hx.1).ne').continuousWithinAt
  have hj : JoinedIn U (a.off y) (a.off t) := by
    apply interval a.cont (a.higher h hy hyt).le
    intro k hk
    obtain ⟨u,hu,rfl⟩ := intermediate_value_Icc hyt.le hc hk
    exact hmem _ hu
  obtain ⟨hp,hq⟩ := a.correct h (a.lift h hy hyt.le) (he.trans (a.higher h hy hyt)) (a.stay h hy hyt.le hs hh)
  rw [a.angles_eq t (a.charge t)] at heq
  rcases mul_eq_zero.mp heq with ha|ha
  · exact ⟨_,_,_,hj,hp,ha⟩
  exact ⟨_,_,_,hj,hq,ha⟩

end Twin.Pair

theorem AlignTrio.reach {f : ↥U} (hn : Wheel.NoOrbit f) (hr : profile f = (1,1,2,1)) : Reached f := by
  have hs : 2 ≤ (Zeros.sources f).ncard :=
    (congrArg (fun w : Profile => w.2.2.1) hr).ge
  obtain ⟨a,e,ha,he,hj⟩ := Twin.normalize f.property hs
  obtain ⟨b,hb,hm,he,hk⟩ := a.perturb ha he hj.target_mem
  have hh := mk_eq_of_joined (hj.trans hk).joined_subtype
  have hpr : profile (b.form e) = (1,1,2,1) := (profile_eq hh).symm.trans hr
  have htag : angularTag (b.form e) = 1 := congrArg Prod.fst hpr
  have hsn : (Zeros.sinks (b.form e)).ncard = 1 := congrArg (fun w : Profile => w.2.2.2) hpr
  obtain ⟨p,hp⟩ := ncard_eq_one.mp hsn
  have hp : p ∈ Zeros.sinks (b.form e) := by rw [hp]; simp
  obtain ⟨y,hy,heq,rfl⟩ := b.sink hb he hp
  subst e
  exact (b.reach_mark hb hm hy he hp.2.2 hk.target_mem ((noOrbit_eq hh).mp hn) htag).transport (hj.trans hk)

end Chambers
