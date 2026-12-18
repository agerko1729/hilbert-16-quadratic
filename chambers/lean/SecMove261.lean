import SecWeak261

/-! Reachability of a centered source half-neighborhood is
unchanged by fixed positive time and direct linear changes. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open Chambers.Affine
variable {f g k : Coeff} {c : ℝ} {M : Matrix2}

theorem approaches.scale (h : approaches f k) (hc : 0<c) : approaches f (c • k) := by
  have hv : Continuous (fun g : Coeff => c⁻¹ • g) := by fun_prop
  have he : Tendsto (fun g : Coeff => c⁻¹ • g) (𝓝 (c • k)) (𝓝 k) := by
    simpa only [inv_smul_smul₀ hc.ne'] using hv.tendsto (c • k)
  filter_upwards [he.eventually h] with g hh hg
  have ht : c⁻¹ • g ∈ plus := by
    refine ⟨?_,?_⟩
    · rw [vel,smul_hom,←vel,hg.1,smul_zero]
    rw [smul_tr];exact mul_pos (inv_pos.mpr hc) hg.2
  have hj := hh ht
  simpa only [smul_inv_smul₀ hc.ne'] using hj.trans (joined_scale hj.target_mem hc)

theorem approaches.direct (h : approaches f k) (hc : 0<determinant M) :
    approaches f (change M 0 k) := by
  have hd := det_inv_pos hc
  have hv : Continuous (change (inv M) 0) := continuous_iff_continuousAt.mpr
    (fun _ => change_contAt continuousAt_const continuousAt_const continuousAt_id hd.ne')
  have he : Tendsto (change (inv M) 0) (𝓝 (change M 0 k)) (𝓝 k) := by
    simpa only [linear_reverse hc.ne'] using hv.tendsto (change M 0 k)
  filter_upwards [he.eventually h] with g hh hg
  have hp := change_spec (inv M) 0 g hd.ne'
  have ht : change (inv M) 0 g ∈ plus := by
    have h₁ := hp.forward 0
    have h₂ := (hp.eigenvalues 0).1
    simp only [hg.1,act_zero,add_zero] at h₁ h₂
    exact ⟨h₁,h₂.symm ▸ hg.2⟩
  have hj := hh ht
  exact hj.trans (joined_change hd 0 (hp.regular.mp hj.target_mem)).symm

end Chambers.Hopf

namespace Chambers.Node.Elliptic
open Chambers.Affine
variable {f : Coeff}

theorem Weak.saddle (h : Weak f) :
    ∃ p : Plane, p≠0 ∧ vel f p=0 ∧ ∀ q : Plane, vel f q=0 → q=0 ∨ q=p := by
  have hl := leading_of_good_infinity h.inf
  have hs : (Zeros.saddles f).Finite :=
    (Zeros.finite hl h.sole.simple).subset (fun _ hh => hh.1)
  have he : zeros f = insert 0 (Zeros.saddles f) := by
    ext z
    change vel f z=0 ↔ z=0 ∨ vel f z=0 ∧ det f z <0
    constructor
    · intro hz
      by_cases hn : z=0
      · exact .inl hn
      exact .inr ⟨hz,h.sole.2.2 z hz hn⟩
    rintro (rfl|hp)
    · exact h.sole.1
    exact hp.1
  have hp : 0 ∉ Zeros.saddles f := fun hd => hd.2.not_gt h.sole.2.1
  have hi := (Zeros.index_sum hl h.sole.simple).2
  rw [he,ncard_insert_of_notMem hp hs,h.nodal] at hi
  have hs : (Zeros.saddles f).ncard=1 := by omega
  obtain ⟨p,hp'⟩ := ncard_eq_one.mp hs
  have hn : p ≠ 0 := by rintro rfl;exact hp (hp'.symm ▸ mem_singleton 0)
  rw [hp'] at he
  exact ⟨p,hn,he.symm.subset (.inr rfl),fun _ hq => he.subset hq⟩

theorem delta_negative (hi : ¬badInfinity f) (ha : angularTag f=1) : delta f<0 := by
  rcases lt_or_gt_of_ne ((infinity_regular_iff _).mp hi).2 with hd|hd
  · exact hd
  have he : angularTag f=3 := ite_eq_left hd
  omega

end Chambers.Node.Elliptic
