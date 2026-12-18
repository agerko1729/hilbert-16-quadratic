import CrowdAvoid261
/-! A nodal endpoint is not accumulated by orbits about
the desingularizing focus. A common inner disk would impose
nonnegative angular speed all around the limiting eigenline. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {p v : Plane} {R : ℝ}

theorem angular_d (f : Coeff) (p v : Plane) :
    HasDerivAt (fun t : ℝ=>ang f (p+t • v)) (dang f p v) 0 := by
  rw [show (fun t : ℝ=>ang f (p+t • v))=
    (fun t=>ang f p+t*dang f p v+t^2*dang f v p+t^3*ang f v) by
    ext t;simp [ang,hom,dang];ring]
  have h := hasDerivAt_id' (0:ℝ)
  have he := (((h.mul_const (dang f p v)).const_add (ang f p)).add
    ((h.pow 2).mul_const (dang f v p))).add ((h.pow 3).mul_const (ang f v))
  simp at he
  exact he

theorem positive_ball (hz : vel f 0=0) (hi : ¬badInfinity f) (hR : 0<R)
    (he : ∀p : Plane,‖p‖<R → 0≤spin f p) : tr f 0^2<4*det f 0 := by
  by_contra! hh
  obtain ⟨v,hv,hrot⟩ := Collar.eigen hh
  have hu : ∀ᶠ x in 𝓝[>] (0:ℝ),‖x • v‖<R := by
    have hk : Continuous (fun t:ℝ=>‖t • v‖) := by fun_prop
    exact (hk.continuousAt.eventually_lt_const (by simpa using hR)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hu⟩ := (eventually_mem_nhdsWithin.and hu).exists
  let p := x • v
  have hn : p≠0 := smul_ne_zero (show 0<x from hx).ne' hv
  have h₀ : initial f p=0 := by
    unfold p initial
    simp [wedge,act,Collar.rotation] at hrot ⊢
    linear_combination x^2*hrot
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  simp [vel,hom] at h₁ h₂
  have hp : spin f p=ang f p := by
    simp [spin,initial,wedge,act,jac,vel,hom,ang,h₁,h₂] at h₀ ⊢
    linear_combination h₀
  have diff (z : Plane) : spin f z-spin f (-z)=2*ang f z := by
    simp [spin,wedge,vel,hom,ang,h₁,h₂];ring
  have hg : ang f p=0 := by
    linarith only [hp,diff p,he p hu,he (-p) (by rwa [norm_neg])]
  have ha : spin f p=0 := hp.trans hg
  have hb : spin f (-p)=0 := by linarith only [ha,hg,diff p]
  let Z := fun t : ℝ=>p+t • perp p
  have hc : Continuous (fun t=>‖Z t‖) := by unfold Z;fun_prop
  have heq : Z 0=p := by simp [Z]
  have hv' := hc.continuousAt.eventually_lt_const (show ‖Z 0‖<R by rwa [heq])
  let A := fun t=>spin f (Z t)
  let B := fun t=>spin f (-Z t)
  have hmin : IsLocalMin A 0 := by
    filter_upwards [hv'] with y hy
    change spin f (Z 0) ≤ spin f (Z y)
    rw [heq,ha];exact he _ hy
  have hmin' : IsLocalMin B 0 := by
    filter_upwards [hv'] with y hy
    change spin f (-Z 0) ≤ spin f (-Z y)
    rw [heq,hb];exact he _ (by rwa [norm_neg])
  have hd : Differentiable ℝ A := by unfold A Z spin vel wedge hom;fun_prop
  have hd' : Differentiable ℝ B := by unfold B Z spin vel wedge hom;fun_prop
  have hw := (hd 0).hasDerivAt.sub (hd' 0).hasDerivAt
  rw [hmin.deriv_eq_zero,hmin'.deriv_eq_zero,sub_self] at hw
  have hj : HasDerivAt (fun t=>2*ang f (Z t)) 0 0 := by
    rw [show (fun t=>2*ang f (Z t))=A-B by ext z;exact (diff _).symm]
    exact hw
  have hk := ((angular_d f p (perp p)).const_mul 2).unique hj
  rw [dang_turn] at hk
  exact hi ⟨p,hn,hg,.inr (by linarith only [hk])⟩

theorem node_avoided (hs : SimpleZeros f) (hi : ¬badInfinity f) (hz : vel f 0=0)
    (hd : 0<det f 0) (ht : tr f 0≠0) (hn : 4*det f 0≤tr f 0^2) :
    ∀ᶠ g in 𝓝 f, ¬∃G,(field g).PeriodicOrbit G ∧ Guard g G := by
  by_contra! hh
  obtain ⟨R,hR,ha⟩ := Limit.quiet_center hs hi hz hd ht
  apply hn.not_gt (positive_ball hz hi hR ?_)
  intro p hp
  by_cases he : p=0
  · simp [spin,wedge,he]
  by_contra! hj
  have hcont : Continuous (fun g=>spin g p) := by unfold spin wedge vel hom;fun_prop
  obtain ⟨g,⟨G,hG,hk⟩,h₁,h₂⟩ := (hh.and_eventually (ha.and (hcont.continuousAt.eventually_lt_const hj))).exists
  obtain ⟨t,ht,hv⟩ := hk.point he
  have hh := h₁ G hG _ hv.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hh
  have hu : 1<t := by
    by_contra! he
    exact hp.not_ge (hh.trans (mul_le_of_le_one_left (norm_nonneg _) he))
  have hi := rim_inner hv ⟨(inv_pos.mpr ht).le,inv_lt_one_of_one_lt₀ hu⟩
  rw [inv_smul_smul₀ ht.ne'] at hi
  exact h₂.not_gt (hk.positive hi he)
end Chambers.Wheel
