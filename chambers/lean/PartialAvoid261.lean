import PartialTurn261
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Only countably many seeds on a transverse ray can lead to any
of finitely many prescribed points, in either time direction. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
variable {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {p v : Plane} {s t : ℝ}

theorem crossings_countable (h : Rotor f) (hv : v ≠ 0) (ha : ang f v = 0)
    (hz : Trajectory f z) (hw : 0 < (z 0).2) :
    {t : ℝ | ∃ r : ℝ, r ≠ 0 ∧ affine (z t) = r • v}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro t ⟨r,hr,he⟩
  have ht := hz.height_pos hw t
  have hs : 0 < spin f (affine (z t)) := by
    rw [he,h.scale,ha,mul_zero,add_zero]
    exact mul_pos (sq_pos_of_ne_zero hr) (h.rot _ hv)
  have hn : wedge v ((z t).2 • vel f (affine (z t))) ≠ 0 := by
    rw [wedge_scale₂]; refine mul_ne_zero ht.ne' ?_
    rw [spin,he,wedge_scale₁] at hs
    rw [he]; exact right_ne_zero_of_mul hs.ne'
  have hu : HasDerivAt (fun t => wedge v (affine (z t)))
      (wedge v ((z t).2 • vel f (affine (z t)))) t := by
    simpa only [Function.comp_apply,show wedge 0 (affine (z t)) = 0 by simp [wedge],zero_add]
      using wedge_d (hasDerivAt_const t v) (hz.affine_rate ht.ne')
  have hd := hu.eventually_ne (c:=0) hn
  have hh : ∀ᶠ u in 𝓝 t, u ≠ t → wedge v (affine (z u)) ≠ 0 :=
    eventually_nhdsWithin_iff.mp hd
  obtain ⟨S,hsub,ho,htS⟩ := mem_nhds_iff.mp hh
  refine ⟨S,ho,Subset.antisymm ?_ ?_⟩
  · rintro u ⟨hu,⟨a,_,ha⟩⟩
    change u = t
    by_contra hne
    apply hsub hu hne
    rw [ha,wedge_scale₂,wedge_fixed,mul_zero]
  rintro _ rfl; exact ⟨htS,⟨r,hr,he⟩⟩

def Hit (f : Coeff) (v p : Plane) : Set ℝ :=
  {r | r ≠ 0 ∧ ∃ z t, Trajectory f z ∧ z 0 = up (r • v) ∧ z t = up p}

theorem hit_countable (h : Rotor f) (hv : v ≠ 0) (ha : ang f v = 0) (p : Plane) :
    (Hit f v p).Countable := by
  rcases eq_empty_or_nonempty (Hit f v p) with he|⟨r,hr,z,t,hz,h₀,hz'⟩
  · simp [he]
  have ht := crossings_countable h hv ha hz (by rw [h₀]; exact up_pos _)
  apply (ht.image (fun t => ratio v (affine (z t)))).mono
  rintro a ⟨ha,y,s,hy,hy₀,hy'⟩
  have he := (hz.solution.shift t).unique (s:=0) (hy.solution.shift s)
    (by simp only [zero_add,hz',hy'])
  have hh := congrFun he (-s)
  change z (-s+t) = y (-s+s) at hh
  rw [neg_add_cancel,hy₀] at hh
  have hg : affine (z (-s+t)) = a • v := by rw [hh,affine_up]
  exact ⟨-s+t,⟨a,ha,hg⟩,by simp only [hg,ratio_scale hv]⟩

theorem Guard.choose_seed (h : Guard g K) (hf : Rotor f) (hs : (zeros g).Finite) :
    ∃ z, Trajectory f z ∧ 0 < (z 0).2 ∧ affine (z 0) ∈ inner K ∧
      0 < spin f (affine (z 0)) ∧ Avoid g z := by
  obtain ⟨v,hv,ha⟩ := has_root f
  obtain ⟨s,hs',hk⟩ := h.point hv
  have hcnt := hs.countable.biUnion (fun p _ => hit_countable hf hv ha p)
  have hn : ¬Ioo 0 s ⊆ ⋃ p ∈ zeros g, Hit f v p := by
    intro he
    have hc := (hcnt.mono he).measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo,sub_zero] at hc
    exact (ENNReal.ofReal_pos.mpr hs').ne' hc
  obtain ⟨r,hr,hh⟩ := not_subset.mp hn
  let p := r • v
  have hj : p ∈ inner K := by
    have he := rim_inner hk (show r/s ∈ Ico 0 1 from ⟨(div_pos hr.1 hs').le,(div_lt_one hs').2 hr.2⟩)
    rwa [smul_smul,div_mul_cancel₀ _ hs'.ne'] at he
  have hp : 0 < spin f p := by
    unfold p
    rw [hf.scale,ha,mul_zero,add_zero]
    exact mul_pos (sq_pos_of_pos hr.1) (hf.rot _ hv)
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have he : affine (z 0) = p := by rw [hz,affine_up]
  have hm : compact f (z 0) ≠ 0 := by
    intro ht
    have hv := (finite_zero hw.ne' ht).2
    rw [he] at hv
    exact spin_move hp hv
  have hT := hz'.trajectory hm
  refine ⟨z,hT,hw,he.symm ▸ hj,he.symm ▸ hp,?_⟩
  intro t ht
  apply hh
  refine mem_iUnion₂.mpr ⟨_,ht,hr.1.ne',z,t,hT,hz,?_⟩
  exact (up_affine (hT.mem _) (hT.height_pos hw _)).symm

end Chambers.Wheel
