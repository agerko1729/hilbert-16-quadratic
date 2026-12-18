import WheelEnclosed261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {a b s t : ℝ}

def Comparison (f g : Coeff) (K : Set Plane) : Prop :=
  ∀ p ∈ closure (inner K), 0 ≤ wedge (vel g p) (vel f p)

namespace Face
variable (B : Face)
theorem residual_on (h : Guard g K) (hf : Rotor f) (hin : Comparison f g K)
    {r : ℝ} (hr : 0 < spin g (B.boundary h r)) :
    B.radius h r*B.growth f (B.radius h r) r ≤ B.slopeAt h r*B.angular f (B.radius h r) r := by
  have hp := B.pos h r
  have hs := B.positive h.toRotor _ _ hr
  have he := B.inward hf h.toRotor hp (hin _ (Guard.rim_closure (B.mem h r)))
  rw [slopeAt,div_mul_eq_mul_div,le_div_iff₀ hs]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hp.le

theorem stays_neg_on (h : Guard g K) (hf : Rotor f) (hin : Comparison f g K) (hz : Trajectory f z)
    (hab : a ≤ b) (hp : ∀ t ∈ Icc a b, B.patch h z t) (ha : B.gap h z a < 0) :
    B.gap h z b < 0 := by
  obtain ⟨k,hk,he⟩ := weighted (v:=B.gap h z) hab
    (fun t ht => (B.coeff_cont h hz (hp t ht)).continuousWithinAt) (by
      intro t ht
      have hw := hp t ht
      refine ⟨_,B.gap_rate h hf hz hw,add_le_of_nonpos_right ?_⟩
      exact mul_nonpos_of_nonneg_of_nonpos hw.1.le (sub_nonpos.mpr (B.residual_on h hf hin hw.2.2)))
  exact he.trans_lt (mul_neg_of_pos_of_neg hk ha)

end Face
theorem Guard.trap_on (h : Guard g K) (hf : Rotor f) (hin : Comparison f g K)
    (hzero : ∀ p ∈ rim K, vel g p ≠ 0) (hz : Trajectory f z)
    (hw : 0 < (z s).2) (hp : affine (z s) ∈ inner K) (hst : s ≤ t) :
    affine (z t) ∈ inner K := by
  by_contra ht
  let T := Icc s t ∩ ((affine ∘ z) ⁻¹' (inner K)ᶜ)
  have hc := affine_cont hz hw
  have hT : IsCompact T := isCompact_Icc.inter_right ((inner_open h.finiteSize.isClosed).isClosed_compl.preimage hc)
  obtain ⟨v,⟨hv,he⟩,hm⟩ := hT.exists_isLeast ⟨t,⟨hst,le_rfl⟩,ht⟩
  have hs : s < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact he hp)
  have hprior (u : ℝ) (hu : u ∈ Ico s v) : affine (z u) ∈ inner K := by
    by_contra ht
    exact hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans hv.2⟩,ht⟩)
  have hj : affine (z v) ∈ closure (inner K) := by
    apply isClosed_closure.mem_of_tendsto ((hc.tendsto v).mono_left (nhdsWithin_le_nhds (s:=Iio v)))
    filter_upwards [Ioo_mem_nhdsLT hs] with u hu
    exact subset_closure (hprior _ ⟨hu.1.le,hu.2⟩)
  have hd := (h.closure_cases hj).resolve_left he
  have hw' := hz.height_pos hw v
  have hne : vel g (affine (z v)) ≠ 0 := hzero _ hd
  obtain ⟨B,hB⟩ := h.patched hw' hd hne
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (B.patch_open h hz hB)
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hs hab.1)
  have hu₀ : s < u := (le_max_left _ _).trans_lt hu
  have hu₁ : a < u := (le_max_right _ _).trans_lt hu
  have hv' : B.gap h z v = 0 := sub_eq_zero.mpr ((B.is_rim h hB.2.1).mp hd)
  have hu'₀ : B.gap h z u < 0 := sub_neg.mpr
    ((B.inside h (hb ⟨hu₁,hu'.trans hab.2⟩).2.1).mp (hprior _ ⟨hu₀.le,hu'⟩))
  exact (B.stays_neg_on h hf hin hz hu'.le
    (fun w hw => hb ⟨hu₁.trans_le hw.1,hw.2.trans_lt hab.2⟩) hu'₀).ne hv'

theorem Guard.spin_up_on (h : Guard g K) (hf : Rotor f) (hin : Comparison f g K)
    (hz : Trajectory f z) (hw : 0 < (z t).2) (hp : affine (z t) ∈ inner K)
    (he : spin f (affine (z t)) = 0) :
    0 < deriv (fun u => spin f (affine (z u))) t := by
  have hmov := hz.affine_moving hw.ne'
  have hn : affine (z t) ≠ 0 := fun he => hmov (he.symm ▸ hf.base)
  have hg := h.positive hp hn
  obtain ⟨r,hr⟩ := Equator.proportional hn he
  have hv : r ≠ 0 := by rintro rfl; exact hmov (by simpa using hr)
  have ht := hin _ (subset_closure hp)
  rw [hr,wedge_scale₂,wedge_flip] at ht
  have hk : r < 0 := by
    rcases lt_or_gt_of_ne hv with hk|hk
    · exact hk
    exact ((mul_neg_of_pos_of_neg hk (neg_neg_of_pos hg)).not_ge ht).elim
  rw [(spin_d hf hz hw he hr).deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hk) (hf.rot _ hn))

theorem Guard.rotates_on (h : Guard g K) (hf : Rotor f) (hin : Comparison f g K)
    (hzero : ∀ p ∈ rim K, vel g p ≠ 0) (hz : Trajectory f z)
    (hw : 0 < (z s).2) (hp : affine (z s) ∈ inner K)
    (ha : 0 < spin f (affine (z s))) (hst : s ≤ t) :
    0 < spin f (affine (z t)) := by
  rcases hst.eq_or_lt with rfl|hst
  · exact ha
  let A := fun u => spin f (affine (z u))
  have hd : Differentiable ℝ A := by
    have hh : Differentiable ℝ (spin f) := by unfold spin vel hom wedge; fun_prop
    intro u; exact hh.differentiableAt.comp u (hz.affine_rate (hz.height_pos hw u).ne').differentiableAt
  apply FourCycles.Excursion.upcross (f:=A) hst (fun t _ => hd t) _ ha.le
  intro u hu he
  exact h.spin_up_on hf hin hz (hz.height_pos hw u) (h.trap_on hf hin hzero hz hw hp hu.1) he



theorem Guard.winds_on (h : Guard g K) (hf : Rotor f) (hs : vel f 0 = 0 ∧ 0 < det f 0 ∧ 0 < tr f 0)
    (hin : Comparison f g K) (he : ∀ p ∈ rim K, vel g p ≠ 0) :
    ∃ z, Winding f z ∧ shadow z ⊆ closure (inner K) ∧
      ∀ᶠ t in atTop, affine (z t) ∈ inner K ∧ 0 < spin f (affine (z t)) := by
  obtain ⟨z,hz,hw,hp,hrot⟩ := h.launch hf
  obtain ⟨d,hd,hE⟩ := energy_floor hs hz hw
  let S := closure (inner K) ∩ {p | 0 ≤ spin f p} ∩ {p | d ≤ Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hS : IsCompact S := (h.compact_inner.inter_right (isClosed_le continuous_const
    (spin_cont f))).inter_right (isClosed_le continuous_const hc)
  have ht (t : ℝ) (ht : 0 ≤ t) : affine (z t) ∈ inner K ∧ 0 < spin f (affine (z t)) :=
    ⟨h.trap_on hf hin he hz hw hp ht,h.rotates_on hf hin he hz hw hp hrot ht⟩
  have hi : omega z ⊆ up '' S := by
    apply omega_sub (hS.image continuous_up).isClosed
    filter_upwards [eventually_ge_atTop 0] with t ht'
    exact ⟨_,⟨⟨subset_closure (ht t ht').1,(ht t ht').2.le⟩,hE t ht'⟩,
      up_affine (hz.mem t) (hz.height_pos hw t)⟩
  have hu : shadow z ⊆ S := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨_,hm,rfl⟩ := hi hq
    simpa using hm
  have h₀ : (0:Plane) ∉ shadow z := by
    intro he
    have ht : d ≤ Collar.energy f 0 0 := (hu he).2
    simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ht
    exact hd.not_ge ht
  have hg : ∀ p ∈ omega z, 0 < p.2 := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := hi hp
    exact up_pos _
  exact ⟨z,⟨hf,hz,hw,hg,h₀,fun _ h => (hu h).1.2⟩,fun _ h => (hu h).1.1,
    (eventually_ge_atTop 0).mono ht⟩

theorem Guard.produces (h : Guard g K) (h₀ : 0 < tr g 0)
    (hs : vel f 0 = 0 ∧ 0 < det f 0 ∧ 0 < tr f 0)
    (hin : Comparison f g K) (he : ∀ p ∈ rim K, vel g p ≠ 0)
    (hf : (zeros f).Finite) (hsole : ∀ p ∈ closure (inner K), vel f p=0 → p=0) :
    ∃ G, (field f).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 ∧ G ⊆ closure (inner K) := by
  have ha : ∀ᶠ p in 𝓝 (0:Plane), 0 ≤ wedge (vel g p) (vel f p) :=
    Eventually.mono ((inner_open h.finiteSize.isClosed).mem_nhds h.origin)
      fun _ hp => hin _ (subset_closure hp)
  have hr := inward_rotor h.toRotor h₀ hs.1 hs.2.1 hs.2.2 ha
  obtain ⟨z,hz,hk,_⟩ := h.winds_on hr hs hin he
  obtain ⟨G,hG,hp⟩ := hz.loop hf (fun _ hp hv => hz.outside (hsole _ (hk hp) hv ▸ hp))
  have hm := hp.trans hk
  exact ⟨G,hG,h.center hm hG (fun _ hp => hsole _ (subset_closure hp)),hm⟩

end Chambers.Wheel

