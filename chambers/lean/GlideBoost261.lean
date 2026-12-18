import GlideShear261
import TrioStraddle261

/-! Straddling secants reach an alignment with three real
angular directions. The network may meet infinity. -/
open Set Filter
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel AlignTrio
open Duet (L R)
variable (a : Pair) {e t i y : ℝ} {p : Plane} {K : Set Plane}

theorem mixed_network (h : a.Good) (hm : a.μ ≠ 0) (he : |a.β| < e)
    (hu : a.form e ∈ U) (ho : NoOrbit (a.form e)) (ht : e < t)
    (hi : ¬badInfinity (a.form t)) (ha : ¬badFinite (a.form t))
    {N : Network (a.form t)} (hr : N.Pivot (i,0)) : False := by
  have hh : i^2 = 1 := a.axis h hr.zero rfl
  let F := a.atMark i e
  let G := a.atMark i t
  have hp : Pushes (reflect i) (-1,0) (a.form e) F := a.frame hh e
  have hq : Pushes (reflect i) (-1,0) (a.form t) G := a.frame hh t
  have hs : 0 < tr (a.form e) (i,0) := a.source he hh
  have hd : 0 < det F 0 := by rw [←base hh,(hp.eigenvalues _).2]; exact a.regular_axis h hh
  have hb : 0 < tr F 0 := by rw [←base hh,(hp.eigenvalues _).1]; exact hs
  have hlead : LeadingRegular G := leading_of_good_infinity (fun he => hi (hq.inverse.infinity he))
  have hfin : (zeros G).Finite := by
    refine Zeros.finite (leading_of_good_infinity (fun he => hi (hq.inverse.infinity he))) ?_
    exact fun p hp hh => ha (hq.inverse.finite ⟨p,hp,.inl hh⟩)
  have hshift : Rail.Shift F G (t-e) := by
    intro p
    unfold F G; rw [a.spec hh,a.spec hh]
    ext <;> simp; ring
  have hbg : 0 < tr G 0 := by rw [←base hh,(hq.eigenvalues _).1]; exact a.source (he.trans ht) hh
  obtain ⟨K,hK⟩ := (a.rail h hm hh t).side_frame hr hq (base hh) (a.aligned h hh t) hlead
  exact hK.excluded (sub_pos.mpr ht) hshift (a.good_axis h hh t) hd hb hbg
    (hp.regular.mpr hu) (ho.push hp) hlead hfin

theorem mixed_increase (h : a.Good) (hm : a.μ ≠ 0) (he : |a.β| < e)
    (hu : a.form e ∈ U) (ho : NoOrbit (a.form e)) (ht : e < t)
    (hi : ¬badInfinity (a.form t)) (ha : ¬badFinite (a.form t))
    (hk : ∀ p, vel (a.form t) p = 0 → tr (a.form t) p^2 < 4*det (a.form t) p → p.2 = 0)
    (hn : angularTag (a.form t) = 3) : a.form t ∈ U ∧ NoOrbit (a.form t) := by
  have hb (p : Plane) (K : Set Plane) (hr : Round (a.form t) p K) : False := by
    obtain ⟨x,y⟩ := p
    have hy := hk _ hr.zero hr.focus
    change y = 0 at hy
    subst y
    exact a.excluded h hm he hu ho ht hi ha hr
  have hv : NoOrbit (a.form t) := by
    intro z T hz
    obtain ⟨p,hK⟩ := round_orbit hz
    exact hb _ _ hK
  refine ⟨(regular_iff _).mpr ?_,hv⟩
  rintro (he|he|⟨z,T,hz,_⟩|hc)
  · exact ha he
  · exact hi he
  · exact hv _ _ hz
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨⟨x,y⟩,hp⟩ := N.pivot_of_three hi (fun p hp hd => ha ⟨p,hp,.inl hd⟩) hn
  have hy := hk _ hp.zero hp.focus
  change y = 0 at hy
  subst y
  exact a.mixed_network h hm he hu ho ht hi ha hp

theorem mixed_reach (h : a.Good) (hm : a.μ ≠ 0) (hy : a.Deep y) (he : |a.β| < a.charge y)
    (hs : a.T y < 0) (hf : a.off y ∈ U) (ho : NoOrbit (a.off y)) (ht : angularTag (a.off y) = 3) (ha : a.angles y < 0) :
    Reached (a.off y) := by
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
    have hang : angularTag (a.off u) = 3 := by simpa [angularTag,off,form] using ht
    refine (a.mixed_increase h hm he hf ho hch hb ha ?_ hang).1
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

end Chambers.Twin.Pair