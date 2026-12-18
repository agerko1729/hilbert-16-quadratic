import SpiralCompare261

/-! Radial cuts through networks with finite and infinite vertices.
A stationary cut is allowed only at a hyperbolic saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {z : ℝ → Space} {s t : ℝ} {K : Set Plane} {v p : Plane}

structure Sweep (g : Coeff) (K : Set Plane) : Prop extends Rotor g where
  closed : IsClosed K
  nonzero : ∀ {p}, p ∈ K → p ≠ 0
  turns : ∀ p ∈ K, 0 < spin g p ∨ vel g p = 0 ∧ det g p < 0
  through : ∀ p ∈ K, vel g p ≠ 0 → localArc g K p
  covers : ∀ p ≠ 0, reaches K p ∨ 0 ≤ ang g p

namespace Sweep
variable (h : Sweep f K)
include h

theorem weak (hp : p ∈ K) : 0 ≤ spin f p := by
  rcases h.turns _ hp with ht|⟨ht,_⟩
  · exact ht.le
  simp [spin,wedge,ht]

theorem moving (hp : p ∈ K) (hv : vel f p ≠ 0) : 0 < spin f p :=
  (h.turns _ hp).resolve_right fun ht => hv ht.1

theorem origin : (0:Plane) ∈ inner K := by
  intro t _ hp
  exact h.nonzero hp (smul_zero _)

theorem positive (hp : p ∈ inner K) (hn : p ≠ 0) : 0 < spin f p := by
  rcases h.covers p hn with ⟨s,hs,hq⟩|hg
  · have hb : 1 < s := lt_of_not_ge fun hb => hp s ⟨hs.le,hb⟩ hq
    have ht := h.toRotor.inner (h.nonzero hq) (h.weak hq) ⟨inv_pos.mpr hs,inv_lt_one_of_one_lt₀ hb⟩
    rwa [inv_smul_smul₀ hs.ne'] at ht
  rw [h.toRotor.total]
  exact add_pos_of_pos_of_nonneg (h.rot _ hn) hg

theorem closed_spin (hv : v ∈ closure (inner K)) : 0 ≤ spin f v := by
  refine closure_minimal ?_ (isClosed_le continuous_const (spin_cont f)) hv
  intro p hp
  by_cases he : p = 0
  · simp [spin,wedge,he]
  exact (h.positive hp he).le

theorem clear_open_chord (hv : v ∈ closure (inner K)) (hs : s ∈ Ico 0 1) : s • v ∉ K := by
  intro hp
  have hn := h.nonzero hp
  have hv' : v ≠ 0 := by intro he; simp [he] at hn
  have hs' : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; simp at hn)
  have hd := h.toRotor.inner hv' (h.closed_spin hv) ⟨hs',hs.2⟩
  obtain ⟨z,hz,hw,hz₀,he⟩ := h.through _ hp (spin_move hd)
  let x := affine ∘ z
  have hc : Continuous x := continuous_iff_continuousAt.mpr
    (fun t => (hz.affine_rate (hz.height_pos hw t).ne').continuousAt)
  have hD : 0 < deriv (fun t => wedge v (x t)) 0 := by
    have hd' := (line_d v (hz.affine_rate hw.ne')).deriv
    change deriv (fun t => wedge v (x t)) 0 = _ at hd'
    rw [hd',wedge_scale₂,hz₀]
    rw [spin,wedge_scale₁] at hd
    exact mul_pos hw (pos_of_mul_pos_right hd hs'.le)
  obtain ⟨w,⟨t,r,hr,hx⟩,hwi⟩ :=
    mem_closure_iff_nhds.mp hv _ (slide hc hv' ⟨hs',hs.2⟩ hz₀ hD)
  exact hwi r ⟨hr.1.le,hr.2.le⟩ (hx ▸ he t)

theorem closure_cases (hv : v ∈ closure (inner K)) : v ∈ inner K ∨ v ∈ rim K := by
  by_cases hn : v ∈ K
  · exact .inr ⟨hn,fun _ hs => h.clear_open_chord hv hs⟩
  left
  intro r hr
  rcases hr.2.eq_or_lt with he|he
  · simpa [he] using hn
  exact h.clear_open_chord hv ⟨hr.1,he⟩

end Sweep

theorem Sweep.trap (h : Sweep g K) (hf : Rotor f) (hin : Inward f g)
    (hk : zeros g ⊆ zeros f)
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
  have hm : vel g (affine (z v)) ≠ 0 := fun hh => hz.affine_moving hw'.ne' (hk hh)
  exact B.no_contact hf h.toRotor (fun q _ => hin q) hz hw' rfl (h.moving hd.1 hm) (h.through _ hd.1 hm) hs hprior

theorem Sweep.spin_up (h : Sweep g K) (hf : Rotor f) (hin : Inward f g)
    (hz : Trajectory f z) (hw : 0 < (z t).2) (hp : affine (z t) ∈ inner K)
    (he : spin f (affine (z t)) = 0) :
    0 < deriv (fun u => spin f (affine (z u))) t := by
  have hmov := hz.affine_moving hw.ne'
  have hn : affine (z t) ≠ 0 := fun he => hmov (he.symm ▸ hf.base)
  have hg := h.positive hp hn
  obtain ⟨r,hr⟩ := Equator.proportional hn he
  have hv : r ≠ 0 := by rintro rfl; exact hmov (by simpa using hr)
  have ht := hin (affine (z t))
  rw [hr,wedge_scale₂,wedge_flip] at ht
  have hk : r < 0 := by
    rcases lt_or_gt_of_ne hv with hk|hk
    · exact hk
    exact ((mul_neg_of_pos_of_neg hk (neg_neg_of_pos hg)).not_ge ht).elim
  rw [(spin_d hf hz hw he hr).deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hk) (hf.rot _ hn))

theorem Sweep.rotates (h : Sweep g K) (hf : Rotor f) (hin : Inward f g)
    (hk : zeros g ⊆ zeros f)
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
  exact h.spin_up hf hin hz (hz.height_pos hw u) (h.trap hf hin hk hz hw hp hu.1) he

theorem Sweep.escapes (h : Sweep g K) (hz : Trajectory f z) (hw : 0 < (z 0).2)
    (hi : ∀ᶠ t in atTop, affine (z t) ∈ inner K) (he : (p,0) ∈ omega z) :
    ¬ reaches K p := by
  obtain ⟨l,hl,ht⟩ := mapClusterPt_iff_ultrafilter.mp he
  rintro ⟨a,ha,hp⟩
  have hb : (2*a) • p ∈ closure (inner K) := by
    have hc : Continuous (fun q : Space => (2*a) • q.1) := by fun_prop
    apply isClosed_closure.mem_of_tendsto ((hc.tendsto (p,0)).comp ht)
    have h₀ : Continuous (fun q : Space => (2*a)*q.2) := by fun_prop
    have hp' : (2*a)*((p,0):Space).2 < 1 := by simp
    filter_upwards [hi.filter_mono hl,ht.eventually (h₀.continuousAt.eventually_lt continuousAt_const hp')]
      with t hi ht'
    have hw' := hz.height_pos hw t
    have hm : ((2*a)*(z t).2) • affine (z t) = (2*a) • (z t).1 := by
      ext <;> simp [affine] <;> field_simp
    change (2*a) • (z t).1 ∈ closure (inner K)
    exact subset_closure (hm ▸ inner_shrink hi ⟨(mul_pos (mul_pos two_pos ha) hw').le,ht'.le⟩)
  have hno := h.clear_open_chord hb (show (1/2:ℝ) ∈ Ico 0 1 by norm_num)
  rw [smul_smul,show (1/2:ℝ)*(2*a)=a by ring] at hno
  exact hno hp

theorem Sweep.inside (h : Sweep g K) {Y : Plane → ℝ} (hY : Horizon f g K Y) (hz : Trajectory f z)
    (hw : 0 < (z 0).2) (hi : ∀ᶠ t in atTop, affine (z t) ∈ inner K) : ∀ p ∈ omega z, 0 < p.2 := by
  have hn {p : Space} (hp : p ∈ edgeLimit z) : Affine.sq p.1 = 1 ∧ Y p.1 ≠ 0 ∧ 0 ≤ ang g p.1 := by
    obtain ⟨v,t⟩ := p
    have ht : t = 0 := hp.2
    subst t
    have hu : Affine.sq v = 1 := by simpa [Affine.sq] using (in_disk hz.solution hp.1).1
    have hv : v ≠ 0 := by intro h; simp [h,Affine.sq] at hu
    have he := h.escapes hz hw hi hp.1
    exact ⟨hu,fun h' => he (hY.axis v hv h'),(h.covers v hv).resolve_left he⟩
  have hl {p : Space} (hp : p ∈ edgeLimit z) (hv : compact f p = 0) :
      ang f p.1 = 0 ∧ radial f p < 0 := by
    obtain ⟨v,t⟩ := p
    have ht : t = 0 := hp.2
    subst t
    have ha := angular_zero hv
    have hs := hY.strict v ha (hn hp).2.1
    have he : hom f v 0 = radial f (v,0) • v := by
      exact Prod.ext (sub_eq_zero.mp (congrArg (fun q : Space => q.1.1) hv))
        (sub_eq_zero.mp (congrArg (fun q : Space => q.1.2) hv))
    rw [he,wedge_scale₂,wedge_flip] at hs
    exact ⟨ha,neg_of_mul_pos_left hs (neg_nonpos.mpr (hn hp).2.2)⟩
  apply edgeLimit.excluded hz hw
  intro q hq
  apply (hl hq ?_).2
  apply edgeLimit.split hz (hY.cont.comp continuous_fst) (fun _ hp => (hn hp).2.1) _ hq
  intro q hq p hp hq' hp' he
  obtain ⟨a,s⟩ := p
  obtain ⟨b,t⟩ := q
  have hs : s = 0 := hp.2
  have ht : t = 0 := hq.2
  subst t; subst s
  obtain ⟨h₁,h₂,_⟩ := hn hp
  obtain ⟨h₃,h₄,_⟩ := hn hq
  obtain ⟨ha,ha'⟩ := hl hp hp'
  obtain ⟨hb,hb'⟩ := hl hq hq'
  exact Prod.ext (hY.unique a b h₁ h₃ ha hb ha' hb' (he.lt_of_ne' (mul_ne_zero h₂ h₄))).symm rfl

end Chambers.Wheel

