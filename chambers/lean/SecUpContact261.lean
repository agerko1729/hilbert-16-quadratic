import SecUpCap261
import SecUpGap261
import SecUpAxis261

/-! Every active slope is either the saddle eigenline
or the line through the saddle and the additional
equilibrium at equality in the radial gap. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Up
open Chambers.Affine Wheel
variable {f : Coeff} {p : Plane}

theorem classify (hp : p∈loads f) :
    p=(axis f,0) ∨ p=score f (1,0) ∨ ∃ z,p=score f (z,1) := by
  rcases hp with hp|⟨q,hq,rfl⟩
  · exact .inl hp
  have hn : q≠0 := by intro he;rw [he] at hq;simp at hq
  right
  by_cases he : q.2=0
  · left
    have hx : q.1≠0 := fun e => hn (Prod.ext e he)
    have hu : q=q.1 • (1,0) := by ext <;> simp [he]
    nth_rw 1 [hu]
    exact scale_score hx
  right
  refine ⟨q.1/q.2,?_⟩
  nth_rw 1 [pin_eq he,pin_scale]
  exact scale_score he

namespace Root
variable (h : Root f) {K : Set Plane} {s t z : ℝ}
include h

theorem horizontal_score : (score f (1,0)).1<axis f ∧ 0<(score f (1,0)).2 := by
  simp [score,Up.power,base,Up.tangent,axis]
  exact ⟨(div_lt_div_iff_of_pos_right h.up).mpr (lt_add_of_pos_right _ (Real.sqrt_pos.mpr h.amp_pos)),
    div_pos h.amp_pos h.up⟩

theorem upright (z : ℝ) : 0<(score f (z,1)).2 := div_pos (h.base_eq z) (h.power (by simp))

theorem zero_env : env f 0=0 := by
  obtain ⟨p,hp,he⟩ := (h.maximum 0).1
  have hh : 0≤p.2 := by
    rcases classify hp with rfl|rfl|⟨z,rfl⟩
    · exact le_rfl
    · exact h.horizontal_score.2.le
    exact (h.upright _).le
  have hu := h.high 0
  unfold cost at he
  linarith only [he,hh,hu]

theorem begin : W f 0=f := by rw [W,h.zero_env,start]

theorem active_high (ht : 0≤t) (hp : active f t p) (hv : 0<p.2) : axis f<p.1 := by
  have hu := h.high t
  rw [←hp.2,cost] at hu
  by_contra! hn
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hn ht]

theorem additional (ht : 0≤t) (hp : active f t (score f (z,1))) :
    ∃ y≠0,vel (W f t) (line (score f (z,1)).1 y)=0 := by
  let q:=(score f (z,1)).1
  let a:=ang f (z,1)
  let b:=Up.power f (z,1)
  have hb : 0<b := h.power (by simp)
  have hq : axis f<q := h.active_high ht hp (h.upright _)
  have hm : q*b=z*b+a := by
    have hv := h.tangent (z,1)
    change 1*Up.tangent f (z,1)=z*b+a at hv
    change Up.tangent f (z,1)/b*b=_
    rw [div_mul_cancel₀ _ hb.ne'];linarith only [hv]
  have ha : a≠0 := by
    intro he
    rw [he,add_zero] at hm
    have hh := mul_right_cancel₀ hb.ne' hm
    exact h.nonzero (hq.le.trans_eq hh) he
  let y:= -b/a
  have hy : y≠0 := div_ne_zero (neg_ne_zero.mpr hb.ne') ha
  have hya : y*a= -b := div_mul_cancel₀ _ ha
  refine ⟨y,hy,?_⟩
  have he : line q y=pin z y := by
    refine Prod.ext ?_ rfl
    change 1+q*y=z*y
    apply mul_left_cancel₀ hb.ne'
    linear_combination y*hm+hya
  rw [he,W,vel,h.off hy]
  constructor
  · change 1*b+y*a=0;linarith only [hya]
  rw [h.gap_cost,hp.2,sub_self,mul_zero]

theorem clear_active (ht : 0≤t) (hp : active f t p)
    (hk : ∀ p∈closure (inner K),p≠0→0<spin f p) : clear (W f t) K p.1 := by
  rcases classify hp.1 with rfl|rfl|⟨z,rfl⟩
  · apply h.high_clear hk le_rfl
    left
    have he := hp.2
    unfold cost at he
    change eig f (axis f)+t*axis f-env f t=0
    rw [h.axis_eq];linarith only [he]
  · exact (h.horizontal_score.1.not_gt (h.active_high ht hp h.horizontal_score.2)).elim
  exact h.high_clear hk (h.active_high ht hp (h.upright _)).le (.inr (h.additional ht hp))

end Root
end Chambers.SecPair.Up
