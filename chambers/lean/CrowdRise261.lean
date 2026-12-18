import CrowdVenture261

/-! An unmarked positive equilibrium cannot cross from
source to sink during the inward turn. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F M reachTime detM_pos rate_sign D_pos)
variable {f : Coeff} {a b t : ℝ} {s z : Plane}
namespace Venture
variable (h : Venture a b f s)
include h
theorem det_now (t : ℝ) (p : Plane) : det (F a b f t) p=determinant (M a b t)*det f p :=
  SaddleForm.det_left _ _ _
theorem tr_now (t : ℝ) (p : Plane) : tr (F a b f t) p=tr f p+t*Node.Elliptic.rate a b (jac f p) := by
  rw [←trace_jac,F,Node.jac_left,Node.Elliptic.slope,trace_jac]

theorem better (ht : t∈Icc 0 (reachTime a b f)) (hne : z≠0)
    (hz : vel f z=0) (hd : 0<det f z) (hp : 0<tr f z) : 0<tr (F a b f t) z := by
  by_contra! hr
  have hc : Continuous (fun u=>tr (F a b f u) z) := by
    simp_rw [h.tr_now];fun_prop
  have he : 0≤tr (F a b f 0) z := by rw [Node.Elliptic.start];exact hp.le
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' ht.1 hc.continuousOn ⟨hr,he⟩
  let g := F a b f v
  change tr g z=0 at he
  have hd' : 0<det g z := by rw [h.det_now];exact mul_pos (detM_pos h.pos v) hd
  have hf : tr g z^2<4*det g z := by rw [he];linarith only [hd']
  have hf' : Node.Focus (jac g z) := by rwa [Node.Focus,trace_jac,determinant_jac]
  have hi : v∈Icc 0 (reachTime a b f) := ⟨hv.1,hv.2.trans ht.2⟩
  have ha := h.active hi
  have hy := Sense.opposite ha.zero ((h.fixed v z).mpr hz) hne (focal ha) hf
  have hu : 0<Network.sense g 0 := by
    simpa [Network.sense,Wheel.initial,act,wedge] using (h.rotates hi).rot (1,0) (by simp)
  have hx : (jac g z).1.2<0 := neg_of_mul_neg_right hy hu.le
  have hrate := neg_of_mul_pos_right (rate_sign h.pos hf') hx.le
  change -Node.Elliptic.rate a b (jac (F a b f v) z)<0 at hrate
  rw [F,Node.jac_left,Node.Elliptic.flow,trace_jac] at hrate
  have hpos : 0<Node.Elliptic.rate a b (jac f z) := by
    linarith only [hrate,mul_nonneg hv.1 (mul_pos (D_pos h.pos) hp).le]
  rw [h.tr_now] at hr
  linarith only [hr,hp,mul_nonneg ht.1 hpos.le]

theorem stable_dark (ht : t∈Icc 0 (reachTime a b f)) : Dark (F a b f t) 0 := by
  intro z v hn hv he he' hd hd' h₁ h₂
  have hk := detM_pos h.pos t
  rw [h.det_now] at hd hd'
  have hz := ((h.fixed t z).mp he)
  have hw := ((h.fixed t v).mp he')
  have hx := pos_of_mul_pos_right hd hk.le
  have hy := pos_of_mul_pos_right hd' hk.le
  exact h.dark z v hn hv hz hw hx hy
    (le_of_not_gt (fun ha=>h₁.not_gt (h.better ht hn hz hx ha)))
    (le_of_not_gt (fun ha=>h₂.not_gt (h.better ht hv hw hy ha)))

theorem solo (t : ℝ) (p : Plane) (hp : vel (F a b f t) p=0) (hd : det (F a b f t) p<0) : p=s := by
  rw [h.det_now] at hd
  exact h.unique _ ((h.fixed t p).mp hp) (neg_of_mul_neg_right hd (detM_pos h.pos t).le)
end Venture
end Chambers.Fence.Crowd
