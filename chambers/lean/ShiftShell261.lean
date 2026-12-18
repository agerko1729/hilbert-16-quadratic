import ShiftBack261
import ShiftSeed261
import WheelNoLoop261
import WheelCompareOn261

/-! For two rotating guards the outer field may have
moving knots. One strict direction on the inner guard
suffices to distinguish the inner and annular orbits. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {r : ℝ}

theorem Guard.hit_in (h : Guard g K) (hr : Rotor f) (hg : (field f).PeriodicOrbit G)
    (hs : G ⊆ closure (inner K)) (ha : FourCycles.Surrounds G 0)
    (hc : ∀ p ∈ rim K, p.2 ≠ 0 → 0 < wedge (vel g p) (vel f p)) : (G ∩ inner K).Nonempty := by
  obtain ⟨p,hp,hx⟩ := Collar.meet ha (v:=(0,1)) (by simp)
  have hy : p.2 ≠ 0 := by
    intro hn
    have he : p=0 := Prod.ext (by simpa [wedge] using hx) hn
    exact ha.1 (he ▸ hp)
  obtain ⟨z,T,hz,hz'⟩ := Lift.of_periodic hg
  rw [←lift_eq hz'] at hp hs
  obtain ⟨t,rfl⟩ := hp
  rcases h.closure_cases (hs (mem_range_self t)) with hi|hi
  · exact ⟨_,(lift_eq hz').subset (mem_range_self t),hi⟩
  have he := hc _ hi hy
  have hm : vel g (affine (z t)) ≠ 0 := by intro e;simp [e,wedge] at he
  obtain ⟨v,r,hr',hv,ht,hu⟩ := h.cross_value hr hz.toTrajectory (hz.interior t) hi hm
  rw [wedge_flip] at ht
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (ht.trans_lt (mul_neg_of_pos_of_neg hr' (neg_neg_of_pos he))) hv
  exfalso
  have he' : ∀ᶠ u in 𝓝[<] t, False := by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with u hh hu hx
    rw [sign_pos (sub_pos.mpr (show u<t from hx))] at hh
    exact (sign_eq_one_iff.mp hh).not_ge (hu (hs (mem_range_self u)))
  exact he'.exists.choose_spec

theorem Guard.between_orbit (h : Guard g K) (hr : Rotor f) (b : Guard k H)
    (he : PartialTurn g f K) (hp : RadialPush f K) (hi : Comparison f k H) (hb : RegularRim k H)
    (hf : (zeros f).Finite) (hg : (zeros g).Finite)
    (hK : p ∈ rim K) (hr₀ : 0<r) (hr₁ : r<1) (hH : r • p ∈ rim H) (hu : 0 < spin f (r • p)) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ (inner H)ᶜ ∧ FourCycles.Surrounds G 0 := by
  have hc : Continuous (fun t : ℝ => spin f (t • p)) := (spin_cont f).comp (continuous_id.smul continuous_const)
  obtain ⟨a,c,hac,hc'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.continuousAt.eventually_const_lt hu)
  let W := inner K ∩ (inner H)ᶜ
  have ha (t : ℝ) (ht : t ∈ Ioo r (min c 1)) : t • p ∈ W ∧ 0 < spin f (t • p) := by
    have ht' := hr₀.trans ht.1
    refine ⟨⟨rim_inner hK ⟨ht'.le,ht.2.trans_le (min_le_right _ _)⟩,?_⟩,
      hc' ⟨hac.1.trans ht.1,ht.2.trans_le (min_le_left _ _)⟩⟩
    intro he
    apply he (r/t) ⟨(div_pos hr₀ ht').le,(div_lt_one ht').mpr ht.1 |>.le⟩
    rw [smul_smul,div_mul_cancel₀ _ ht'.ne']
    exact hH.1
  obtain ⟨z,hz,hw,⟨hm,ho⟩,hs,hn⟩ := shell_seed (h.nonzero hK.1) (lt_min hac.2 hr₁) hg ha
  let S := (closure (inner K) ∩ (inner H)ᶜ) ∩ {p | 0 ≤ spin f p}
  have hS : Box f S := ⟨hr,(h.compact_inner.inter_right (inner_open b.finiteSize.isClosed).isClosed_compl).inter_right
    (isClosed_le continuous_const (spin_cont f)),fun _ hx he =>
      hx.1.2 ((hp.sole hx.1.1 he).symm ▸ b.origin),fun _ h => h.2⟩
  have hk (t : ℝ) (ht : t≤0) := subset_closure (h.trap_back hr he hn hz hw hm ht)
  have hlim (t : ℝ) (ht : t≤0) : affine (z t) ∈ S := by
    refine ⟨⟨hk t ht,fun he => ho ?_⟩,(hp.speed hr hz hw hs hk ht).le⟩
    exact b.trap_on hr hi hb hz (hz.height_pos hw t) he ht
  obtain ⟨G,hG,hG'⟩ := hS.backward hf hz hw hlim
  exact ⟨G,hG,fun _ hx => (hG' hx).1.2,h.center (fun _ hx => (hG' hx).1.1) hG
    fun _ ht => hp.sole (subset_closure ht)⟩

end Chambers.Wheel
