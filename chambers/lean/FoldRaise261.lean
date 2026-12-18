import FoldLine261

/-! Approach the coincidence strictly on the two-root side.
The leading part stays fixed. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel Chart.Pair
variable (a : Chambers.Twin.Pair) {e t i : ℝ} {p : Plane}

theorem classified (h : a.Good) (hw : a.Without e) (hp : vel (a.form e) p = 0) :
    ∃ i : ℝ, i^2 = 1 ∧ p = (i,0) := by
  have he := a.zero_axis h hw hp
  exact ⟨p.1,a.axis h hp he,Prod.ext rfl he⟩

theorem interior_good (h : a.Good) (hw : a.Without e) (he : |a.β| < e)
    (hp : vel (a.form e) p = 0) : 0 < det (a.form e) p ∧ 0 < tr (a.form e) p := by
  obtain ⟨i,hi,rfl⟩ := a.classified h hw hp
  exact ⟨a.regular_axis h hi,a.source he hi⟩

theorem boost_turn (p : Plane) : wedge (vel (a.form t) p) (vel (a.form e) p) =
    (t-e)*a.g*p.2^2*(p.1-a.ρ-a.μ*p.2) := by
  rw [a.motion,a.motion];unfold wedge;ring

namespace Frame
variable {a} {M : Matrix2} (h : a.Frame M) (hg : a.Good)
include h hg

theorem oriented {K : Set Plane} (hw : AxisWeb (a.dest M t) (a.img M t (i,0)) K) :
    0 < (jac (a.dest M t) (a.img M t (i,0))).1.2*i := by
  let v : Plane := (1,0)
  let A := jac (a.dest M t) (a.img M t (i,0))
  have ha : 0 < A.1.2*wedge (act M v) (act A (act M v)) :=
    hw.focus.sign ((h.push t).act_ne (by simp [v]))
  have hh : act A (act M v) = act M (act (jac (a.form t) (i,0)) v) := by
    have hu := congrArg (fun B => act B v) ((h.push t).derivative (i,0))
    simpa [A,img,act_comp] using hu
  have hz : wedge v (act (jac (a.form t) (i,0)) v) = 2*a.v*i := by simp [v,wedge,act,form,jac]
  rw [hh,act_wedge,hz] at ha
  have he := mul_pos h.direct (mul_pos (by norm_num : (0:ℝ)<2) hg.2.1)
  apply pos_of_mul_pos_left _ he.le
  change 0 < (A.1.2*i)*_
  linarith only [ha]

theorem gain {e t : ℝ} (hm : a.μ ≠ 0) (ht : e ≤ t) (he : |a.β| < e)
    (h₁ : a.Without e) (h₂ : a.Without t) (hf : Free (a.form e)) : Free (a.form t) := by
  let f := change M (a.frameOffset M t) (a.form e)
  let g := a.dest M t
  have hp : Pushes M (a.frameOffset M t) (a.form e) f := change_spec _ _ _ h.direct.ne'
  have hq : Pushes M (a.frameOffset M t) (a.form t) g := h.push t
  have ha (v : Plane) (hv : vel g v = 0) : 0 < det g v ∧ 0 < tr g v := by
    obtain ⟨w,rfl⟩ := surj_frame hq v
    rw [(hq.eigenvalues w).1,(hq.eigenvalues w).2]
    exact a.interior_good hg h₂ (he.trans_le ht) ((frame_zeros hq w).mp hv)
  have hh : ¬badFinite g := by
    rintro ⟨v,hv,hd|⟨_,hd⟩⟩
    · exact (ha _ hv).1.ne' hd
    exact (ha _ hv).2.ne' hd
  have hfix : zeros f = zeros g := by
    ext q
    obtain ⟨v,rfl⟩ := surj_frame hp q
    rw [frame_zeros hp,frame_zeros hq]
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := a.classified hg h₁ hv
      exact a.root hi
    intro hv
    obtain ⟨i,hi,rfl⟩ := a.classified hg h₂ hv
    exact a.root hi
  have hu : Free f := ⟨hp.regular.mpr hf.1,hf.2.push hp⟩
  have hs : Same f g := same_push M (a.hom_same e t a.ρ) hp hq
  have hb : Free g := by
    refine high_free (h.chart t) (h.k _ _) hh (fun _ hv => (ha _ hv).1.le) ?_
    intro v hv K S hc
    obtain ⟨p,rfl⟩ := surj_frame hq v
    obtain ⟨i,hi,rfl⟩ := a.classified hg h₂ ((frame_zeros hq p).mp hv)
    let r := a.img M t (i,0)
    have hr : 0 < tr f r ∧ 0 < det f r := by
      unfold r img; rw [(hp.eigenvalues _).1,(hp.eigenvalues _).2]
      exact ⟨a.source he hi,a.regular_axis hg hi⟩
    refine boosted hc.web hu (h.chart t).1 (h.k _ _) (h.c _ _) hs hfix (ha _ hv).2 hr.1 hr.2 ?_
    intro q hq'
    obtain ⟨p,rfl⟩ := surj_frame hp q
    rw [hq.forward,hp.forward,act_wedge,a.boost_turn]
    have hα := h.line_inside hg hm h₂ hc hi hq'
    have hβ := Chart.Gain.chain (h.oriented hg hc.web) hα
    change 0 < (jac g (act M (i,0)+a.frameOffset M t)).1.2*(p.1-a.ρ-a.μ*p.2) at hβ
    have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg p.2)) (mul_pos h.direct (mul_pos hg.1 hβ)).le
    linarith only [hh]
  exact ⟨hq.regular.mp hb.1,hb.2.push hq.inverse⟩

end Frame
end Chambers.Twin.Pair
