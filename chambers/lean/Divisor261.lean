import DivisorRate261

/-! A nonlinear divisor obstruction in arbitrary marked coordinates. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Divisor
open Chambers.Affine
variable {f : Coeff} {m : Plane} {K : Set Plane}

theorem neg_phi (V : Plane → ℝ) (b : ℝ) (p : Plane) :
    phi (-f) V b p = -phi f V b p := by rw [phi,Node.neg_tr,Node.neg_vel,map_neg,phi]; ring

def Test.reverse (C : Test f m) : Test (-f) m where
  V := C.V
  a := -C.a
  b := C.b
  v := C.v
  nonzero := by rw [neg_mul,neg_ne_zero]; exact C.nonzero
  smooth := C.smooth
  ne := C.ne
  ray := C.ray
  nonneg p := by rw [neg_phi,neg_mul_neg]; exact C.nonneg p
  pos p h := by rw [neg_phi,neg_mul_neg]; exact C.pos p (by simpa only [Node.neg_vel,neg_ne_zero] using h)

def shift (f : Coeff) (m : Plane) := change Id2 (-m) f

theorem shift_vel (f : Coeff) (m q : Plane) : vel (shift f m) q = vel f (m+q) := by
  have he := (change_spec Id2 (-m) f id_pos.ne').forward (m+q)
  rwa [act_id,act_id,show m+q+-m=q by abel] at he

theorem shift_phi (V : Plane → ℝ) (h : Differentiable ℝ V) (m x : Plane) (b : ℝ) :
    phi (shift f m) (fun x => V (m+x)) b x = phi f V b (m+x) := by
  have he := ((change_spec Id2 (-m) f id_pos.ne').eigenvalues (m+x)).1
  rw [act_id,show m+x+-m=x by abel] at he
  have ht : HasFDerivAt (fun x => V (m+x)) (fderiv ℝ V (m+x)) x := by
    simpa [Function.comp_def] using! ((h (m+x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).const_add m))
  rw [phi,phi,ht.fderiv,shift_vel,shift,he]

def Test.center (C : Test f m) : Test (shift f m) 0 where
  V := fun x => C.V (m+x)
  a := C.a
  b := C.b
  v := C.v
  nonzero := C.nonzero
  smooth := C.smooth.comp (contDiff_const.add contDiff_id)
  ne := C.ne
  ray t ht := by simpa using C.ray t ht
  nonneg p := by rw [shift_phi _ (C.smooth.differentiable one_ne_zero)]; exact C.nonneg _
  pos p h := by
    rw [shift_phi _ (C.smooth.differentiable one_ne_zero)]
    exact C.pos _ (by simpa only [shift_vel] using h)

theorem Test.no_positive_round (C : Test f m) (h : Wheel.Round f m K) (hf : (zeros f).Finite)
    (hs : 0 < Network.sense f m) : False := by
  have h₁ := (h.guard (change_spec Id2 (-m) f id_pos.ne') (by simp [act_id]) (mul_pos id_pos hs)).1
  have he : zeros (shift f m) = (fun q : Plane => m+q) ⁻¹' zeros f := by
    ext p
    change vel (shift f m) p=0 ↔ vel f (m+p)=0
    rw [shift_vel]
  have ht : (zeros (shift f m)).Finite := by
    rw [he]; exact hf.preimage (fun _ _ _ _ h => add_left_cancel h)
  exact C.center.no_guard h₁ ht

theorem Test.no_round (C : Test f m) (h : Wheel.Round f m K) (hf : (zeros f).Finite) : False := by
  have hn : Network.sense f m ≠ 0 := by
    intro he
    have ht := h.focus
    rw [←trace_jac,←determinant_jac] at ht
    unfold Network.sense at he
    unfold trace determinant wedge at ht
    rw [he] at ht
    nlinarith only [ht,sq_nonneg ((jac f m).1.1-(jac f m).2.2)]
  rcases lt_or_gt_of_ne hn with hs|hs
  · have he : zeros (-f) = zeros f := by ext p; simp [zeros,Node.neg_vel]
    exact C.reverse.no_positive_round h.neg (he.symm ▸ hf) (by rw [Wheel.sense_neg]; exact neg_pos.mpr hs)
  exact C.no_positive_round h hf hs

def controls (f : Coeff) := ∀ p, vel f p = 0 → tr f p^2 < 4*det f p → Nonempty (Test f p)

theorem no_orbit (h : controls f) (hf : (zeros f).Finite) {z : ℝ → Space} {T : ℝ}
    (hz : ClosedOrbit f z T) : False := by
  obtain ⟨m,hm⟩ := Wheel.round_orbit hz
  exact (h m hm.zero hm.focus).some.no_round hm hf

theorem no_circuit (h : controls f) (hi : ¬badInfinity f) (hs : SimpleZeros f)
    (hu : Network.WeakUnique f) (hN : ∀ N : Network f, N.Interior) : ¬circuit f := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨m,hm⟩ := N.pivot_finite hi hs hu (hN _)
  obtain ⟨K,hK⟩ := Wheel.round_network (hN _) hm
  exact (h m hm.zero hm.focus).some.no_round hK (Zeros.finite (leading_of_good_infinity hi) hs)

end Chambers.Divisor
