import CrowdReverse261

open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F M reachTime detM_pos rate_sign D_pos)
variable {f : Coeff} {a b t : ℝ} {s : Plane}
namespace Expedition
variable (h : Expedition a b f s)
include h
theorem competitor : ∃z,z≠0 ∧ vel f z=0 ∧ 0<det f z ∧ tr f z<0 := by
  have hp : (Zeros.sinks f).ncard=1 := congrArg (fun h=>h.2.2.2) h.profile_eq
  obtain ⟨z,hz⟩ := ncard_eq_one.mp hp
  have hv : z∈Zeros.sinks f := by rw [hz];rfl
  exact ⟨z,fun he=>h.source.not_gt (he ▸ hv.2.2),hv⟩

theorem out_clear (he : equalCounts (sizes f 0)) (ht : t≤0)
    (ho : ∀v∈Icc t 0,Offshore a (F a b f v) s) : Clear (F a b f t) 0 := by
  let k := h.toVenture
  let g := F a b f t
  have ha := k.afloat ht (ho t ⟨le_rfl,ht⟩)
  have hx : tr g 0>0 := k.lower (ht.trans_lt k.duration)
  obtain ⟨v,hne,hv,hd,hp⟩ := h.competitor
  have hn := k.worse ht ho hne hv hd hp
  have hD : 0<det g v := by rw [k.det_now];exact mul_pos (detM_pos h.pos t) hd
  intro z hz hc hf
  have hv' := (k.fixed t v).mpr hv
  have h₁ := ha.other z v hz hc hf hv' hD (mul_neg_of_pos_of_neg hx hn)
  subst z
  have h₂ := Sense.opposite ha.active.zero hc hz (focal ha.active) hf
  have h₃ := neg_of_mul_neg_right h₂ (k.outward ht (ho t ⟨le_rfl,ht⟩)).le
  have hh : Wheel.OrderedFocus f g v := by
    refine ⟨hd,mul_pos_of_neg_of_neg hp hn,?_⟩
    have hu : 0<Wheel.handed g v := mul_pos_of_neg_of_neg hn h₃
    intro q
    apply mul_nonneg hu.le
    rw [show g=leftPair f (M a b t) from rfl,SaddleForm.vel_left,Node.Elliptic.sign]
    apply neg_nonneg.mpr
    by_cases he : vel f q=0
    · simp [he,Node.Q]
    exact mul_nonpos_of_nonpos_of_nonneg ht (Node.Q_pos h.pos he).le
  apply hh.clear h.regular (fun hu=>hne (unique_of_equal he hu)) (Node.left_zeros (detM_pos h.pos t).ne' f) hv'
  rwa [Node.Focus,trace_jac,determinant_jac]

theorem out_regular (he : equalCounts (sizes f 0)) (ht : t≤0)
    (ho : ∀v∈Icc t 0,Offshore a (F a b f v) s) : F a b f t∈U := by
  let k := h.toVenture
  have ha := k.afloat ht (ho t ⟨le_rfl,ht⟩)
  have hp := h.out_clear he ht ho
  apply (regular_iff _).mpr
  rintro (hn|hn|hn|hn)
  · exact hp.finite (k.simple _) (k.lower (ht.trans_lt k.duration)).ne' hn
  · exact (k.base _).inf hn
  · exact ha.clean.no_neutral hp.alone hn
  exact hp.free (k.base _).inf (k.base _).dir (k.simple _) (k.filled _) ha.active.zero ha.active.det ha.safe hn
end Expedition
end Chambers.Fence.Crowd
