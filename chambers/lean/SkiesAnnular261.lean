import SkiesEnclosed261

/-! A periodic image in the closed unbounded swept region
must surround a zero in its open interior. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {K G : Set Plane} {m p : Plane}

theorem Sweep.contract (h : Sweep g K) (hp : p ∈ closure (inner K))
    {r : ℝ} (hr : r ∈ Ico 0 1) : r • p ∈ inner K := by
  intro s hs
  rw [smul_smul]
  exact h.clear_open_chord hp
    ⟨mul_nonneg hs.1 hr.1,(mul_le_of_le_one_left hr.1 hs.2).trans_lt hr.2⟩

theorem Sweep.within_region (h : Sweep g K) (hG : G ⊆ closure (inner K))
    (hc : FourCycles.Surrounds G m) : m ∈ inner K := by
  by_contra hn
  have h₀ : m ≠ 0 := fun he => hn (he.symm ▸ h.origin)
  let B : Face := ⟨m,h₀⟩
  let step := fun s : ℝ => s • m
  have hd : Continuous step := by unfold step; fun_prop
  have hu : step '' Ici 1 ⊆ connectedComponentIn Gᶜ m := by
    apply (isPreconnected_Ici.image _ hd.continuousOn).subset_connectedComponentIn
      ⟨1,le_rfl,one_smul _ _⟩
    rintro _ ⟨s,hs,rfl⟩ he
    rcases (show 1 ≤ s from hs).eq_or_lt with rfl|ht
    · exact hc.1 (by simpa [step] using he)
    have hp := h.contract (hG he) ⟨(inv_pos.mpr (zero_lt_one.trans ht)).le,inv_lt_one_of_one_lt₀ ht⟩
    apply hn
    simpa [step,(zero_lt_one.trans ht).ne'] using hp
  obtain ⟨M,hM⟩ := (hc.2.isCompact_closure.image B.cont_x).bddAbove
  have ht : 1 ≤ |M|+1 := by linarith [abs_nonneg M]
  have hh := hM (mem_image_of_mem B.X (subset_closure (hu (mem_image_of_mem step ht))))
  have hv (s : ℝ) : B.X (step s)=s := by
    change B.X (s • B.e)=s
    rw [←B.mid,←B.scale,B.x_point,mul_one]
  rw [hv] at hh
  linarith [le_abs_self M]

theorem Sweep.center (h : Sweep g K) (hG : G ⊆ closure (inner K))
    (hc : (field f).PeriodicOrbit G) (hz : ∀ v ∈ inner K, vel f v=0 → v=0) :
    FourCycles.Surrounds G 0 := by
  obtain ⟨m,⟨hm,_⟩,hs,_⟩ := FourCycles.periodic_orbit_mark hc
  rw [field_eval] at hm
  exact hz _ (h.within_region hG hs) hm ▸ hs


end Chambers.Wheel
namespace Chambers.Skies
open Chambers.Affine Wheel Lift Limit
variable {f g : Coeff} {K G H : Set Plane} {d : ℝ}

theorem annular (h : Sweep g K) (hi : Within f g K) (hu : StrictEnd f g K)
    (hr : Rotor f) (hf : (zeros f).Finite) (hs : ∀ p ∈ closure (inner K), vel f p = 0 → p=0)
    (heq : zeros g ⊆ zeros f) (hd : 0<d)
    (b : Guard (bias f (-d)) H) (he : H ⊆ inner K) (hv : ∀ p ∈ H, vel (bias f (-d)) p≠0) :
    ∃ G, (field f).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 ∧ G ⊆ (inner H)ᶜ := by
  have ht : bias (bias f (-d)) d=f := by rw [bias_add,neg_add_cancel,bias_zero]
  obtain ⟨r,_,hp⟩ := b.point (show ((1,0):Plane) ≠ 0 by simp)
  let p : Plane := r • (1,0)
  have ha : p ∈ inner K := he hp.1
  have hb : p ∉ inner H := fun he => inner_ne he hp.1
  have hp' : 0 < spin f p := by
    rw [←bias_spin f (-d)]
    exact (b.moving hp).resolve_right (hv _ hp.1)
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have hh : affine (z 0)=p := by rw [hz,affine_up]
  have ha' := hh.symm ▸ ha
  have hrot := hh.symm ▸ hp'
  have hT := hz'.trajectory (fun he => spin_move hrot (finite_zero hw.ne' he).2)
  have hav : Avoid g z := fun t hv => hT.affine_moving (hT.height_pos hw t).ne' (heq hv)
  have hm (t : ℝ) (ht' : 0 ≤ t) : affine (z t) ∈ inner K ∧ 0 < spin f (affine (z t)) ∧
      affine (z t) ∉ inner H := by
    refine ⟨h.trap_within hr hi hav hT hw ha' ht',h.rotates_within hr hi hav hT hw ha' hrot ht',fun he => hb ?_⟩
    rw [←hh]
    exact b.run_bwd (ht.symm ▸ hT) hd (hT.height_pos hw t) he ht'
  have hu' := h.repels hu hT hw (fun t ht => (hm t ht).1)
  let S := closure (inner K) ∩ {p | 0 ≤ spin f p} ∩ (inner H)ᶜ
  have hS : IsClosed S := (isClosed_closure.inter (isClosed_le continuous_const (spin_cont f))).inter
    (inner_open b.finiteSize.isClosed).isClosed_compl
  have hc : shadow z ⊆ S := by
    apply shadow_sub hS _ hu'
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ⟨⟨subset_closure (hm t ht).1,(hm t ht).2.1.le⟩,(hm t ht).2.2⟩
  have h₀ : (0:Plane) ∉ shadow z := fun he => (hc he).2 b.origin
  have hwind : Winding f z := ⟨hr,hT,hw,hu',h₀,fun _ h => (hc h).1.2⟩
  obtain ⟨G,hg,hk⟩ := hwind.loop hf fun p hp hq => h₀ (hs p (hc hp).1.1 hq ▸ hp)
  exact ⟨G,hg,h.center (fun _ hx => (hc (hk hx)).1.1) hg (fun _ hx => hs _ (subset_closure hx)),
    fun _ hx => (hc (hk hx)).2⟩

theorem contradiction (h : Sweep g K) (hi : Within f g K) (hu : StrictEnd f g K)
    (hr : Rotor f) (hf : (zeros f).Finite) (hs : ∀ p ∈ closure (inner K), vel f p = 0 → p=0)
    (heq : zeros g ⊆ zeros f) (ht : tr f 0<0) (hx : 0<det f 0) (hp : noPair f) (hd : 0<d)
    (b : Guard (bias f (-d)) H) (he : H ⊆ inner K) (hv : ∀ p ∈ H, vel (bias f (-d)) p≠0) : False := by
  obtain ⟨G,hg,hf',hi⟩ := annular h hi hu hr hf hs heq hd b he hv
  have hj := b.inner_orbit hd
  rw [bias_add,neg_add_cancel,bias_zero] at hj
  obtain ⟨I,hI,hh,hk⟩ := hj ht hx hf
  have he := hp ⟨hI,hk⟩ ⟨hg,hf'⟩
  obtain ⟨z,_,_,_,rfl⟩ := hI
  exact hi (he.subset (mem_range_self 0)) (hh (mem_range_self 0))

end Chambers.Skies
