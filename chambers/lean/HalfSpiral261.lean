import SpiralExclude261

/-! The same radial trapping argument in an open neighborhood
of the whole disk swept by the rays, with no hypothesis on
affine equilibria outside that disk. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {z : ℝ → Space} {s t : ℝ} {K : Set Plane} {Y : Plane → ℝ}

def Touches (f g : Coeff) (K : Set Plane) :=
  ∀ p ∈ K ∪ inner K, 0 ≤ wedge (vel g p) (vel f p)

theorem Spiral.trap_local (h : Spiral g K) (hf : Rotor f) (hin : Touches f g K)
    (hz : Trajectory f z)
    (hw : 0 < (z s).2) (hp : affine (z s) ∈ inner K) (hst : s ≤ t) :
    affine (z t) ∈ inner K := by
  by_contra ht
  let T := Icc s t ∩ ((affine ∘ z) ⁻¹' (inner K)ᶜ)
  have hc := affine_cont hz hw
  have hT : IsCompact T := isCompact_Icc.inter_right ((inner_open h.closed).isClosed_compl.preimage hc)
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
  let B : Face := ⟨affine (z v),h.nonzero hd.1⟩
  exact B.no_contact hf h.toRotor (fun q hq => hin q (.inl hq)) hz hw' rfl (h.moving _ hd.1) (h.through _ hd.1) hs hprior

theorem Spiral.spin_up_local (h : Spiral g K) (hf : Rotor f) (hin : Touches f g K)
    (hz : Trajectory f z) (hw : 0 < (z t).2) (hp : affine (z t) ∈ inner K)
    (he : spin f (affine (z t)) = 0) :
    0 < deriv (fun u => spin f (affine (z u))) t := by
  have hmov := hz.affine_moving hw.ne'
  have hn : affine (z t) ≠ 0 := fun he => hmov (he.symm ▸ hf.base)
  have hg := h.positive hp hn
  obtain ⟨r,hr⟩ := Equator.proportional hn he
  have hv : r ≠ 0 := by rintro rfl; exact hmov (by simpa using hr)
  have ht := hin (affine (z t)) (.inr hp)
  rw [hr,wedge_scale₂,wedge_flip] at ht
  have hk : r < 0 := by
    rcases lt_or_gt_of_ne hv with hk|hk
    · exact hk
    exact ((mul_neg_of_pos_of_neg hk (neg_neg_of_pos hg)).not_ge ht).elim
  rw [(spin_d hf hz hw he hr).deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hk) (hf.rot _ hn))

theorem Spiral.rotates_local (h : Spiral g K) (hf : Rotor f) (hin : Touches f g K)
    (hz : Trajectory f z)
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
  exact h.spin_up_local hf hin hz (hz.height_pos hw u) (h.trap_local hf hin hz hw hp hu.1) he

theorem Spiral.exclude_local (h : Spiral g K) (hi : Touches f g K) (hu : Horizon f g K Y)
    (hf : f ∈ U) (ho : NoOrbit f) (hz : vel f 0 = 0)
    (he : ∀ p ∈ K ∪ inner K, vel f p = 0 → vel g p = 0)
    (hd : 0 < det f 0) (ht : 0 < tr f 0) (ht' : 0 < tr g 0) : False := by
  have hc : ∀ᶠ q in 𝓝 0, 0 ≤ wedge (vel g q) (vel f q) :=
    ((inner_open h.closed).eventually_mem (h.origin)).mono fun q hq => hi q (.inr hq)
  have hr := inward_rotor h.toRotor ht' hz hd ht hc
  obtain ⟨z,hz,hw,hp,hrot⟩ := h.launch hr
  have hs := h.inside hu hz hw ((eventually_ge_atTop 0).mono fun _ ht => h.trap_local hr hi hz hw hp ht)
  obtain ⟨b,hb,hE⟩ := energy_floor ⟨hr.base,hd,ht⟩ hz hw
  let S := closure (inner K) ∩ {p | 0 ≤ spin f p} ∩ {p | b ≤ Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hS : IsClosed S := (isClosed_closure.inter
    (isClosed_le continuous_const (spin_cont f))).inter (isClosed_le continuous_const hc)
  have he' : shadow z ⊆ S := by
    apply shadow_sub hS _ hs
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ⟨⟨subset_closure (h.trap_local hr hi hz hw hp ht),(h.rotates_local hr hi hz hw hp hrot ht).le⟩,hE t ht⟩
  have h₀ : (0:Plane) ∉ shadow z := by
    intro he
    have ht : b ≤ Collar.energy f 0 0 := (he' he).2
    simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ht
    exact hb.not_ge ht
  have hwind : Winding f z := ⟨hr,hz,hw,hs,h₀,fun _ h => (he' h).1.2⟩
  obtain ⟨p,hp,hp',_⟩ := hwind.stationary hf ho
  rcases h.closure_cases (he' hp).1.1 with hk|hk
  · exact spin_move (h.positive hk (fun he => h₀ (he ▸ hp))) (he _ (.inr hk) hp')
  exact spin_move (h.moving _ hk.1) (he _ (.inl hk.1) hp')

end Chambers.Wheel
