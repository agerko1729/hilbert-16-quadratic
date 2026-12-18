import CrowdDuoRegular261
/-! A transverse crossing between a marked source and a
saddle belongs to the marked nest. A second focus rotates
in the opposite direction, forcing the saddle into its
star-shaped interior if its orbit crosses the segment. -/
open Set
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane} {x : ℝ}

theorem peg_vertical (h : Rotor f) (hz : vel f (peg 1)=0) (hx : x∈Ioo 0 1) :
    0<(vel f (peg x)).2 := by
  have hs : spin f (peg 1)=0 := by simp [spin,hz,wedge]
  have hi := h.inner (show peg 1≠0 by simp [peg]) hs.ge hx
  rw [peg_scale,mul_one] at hi
  have he : 0<x*(vel f (peg x)).2 := by simpa [spin,wedge,peg] using hi
  exact pos_of_mul_pos_right he hx.1.le

theorem peg_marks (h : Rotor f) (ha : tr f 0^2<4*det f 0)
    (hz : vel f (peg 1)=0) (hd : det f (peg 1)<0) (hx : x∈Ioo 0 1)
    (hK : (field f).PeriodicOrbit K) (hi : peg x∈K) : FourCycles.Surrounds K 0 := by
  obtain ⟨q,⟨he,hf⟩,hu,_⟩ := FourCycles.periodic_orbit_mark hK
  rw [field_eval] at he
  rw [field_trace,field_det] at hf
  by_cases hn : q=0
  · exact hn ▸ hu
  have hq : 0<det f q := by linarith only [hf,sq_nonneg (tr f q)]
  have hv := Sense.opposite h.base he hn ha hf
  have hp : 0<Network.sense f 0 := by simpa [Network.sense,initial,act,wedge] using h.rot (1,0) (by simp)
  have hk : (jac f q).1.2<0 := neg_of_mul_neg_right hv hp.le
  have hF : Node.Focus (jac f q) := by rwa [Node.Focus,trace_jac,determinant_jac]
  let M := standard f q
  let u := -act M q
  have hM : determinant M<0 := (determinant_standard _ _).trans_lt hk
  let g := change M u f
  have k : Pushes M u f g := change_spec _ _ _ hM.ne
  have ho : act M q+u=0 := add_neg_cancel _
  have hr := rotor_push he hF k ho (mul_pos_of_neg_of_neg hM hk)
  have h₁ := k.conjugacy.periodic hK
  have h₂ := FourCycles.Conjugacy.surrounds_map k.conjugacy.map hu
  rw [show k.conjugacy.map q=0 from ho] at h₂
  have hb := periodic_guard hr (ho ▸ hq.trans_eq (k.eigenvalues q).2.symm) h₁ h₂
  let z := fun t=>act M (peg t)+u
  let v := act M (1,0)
  have hw : vel g (z 1)=0 := by rw [show z 1=act M (peg 1)+u from rfl,k.forward,hz,act_zero]
  have hu : z 1≠0 := by
    intro he
    have hh := k.conjugacy.map.injective (he.trans ho.symm)
    exact hq.not_gt (hh ▸ hd)
  have hh : z x∈rim (k.conjugacy.map '' K) := hb.orbit_rim h₁ (mem_image_of_mem _ hi)
  have hin : z 1∈inner (k.conjugacy.map '' K) := by
    apply hb.arc_enter (v:=fun _=>v) hx.2 _ _ (Guard.rim_closure hh)
    · intro t _
      have hz' : z=fun y : ℝ=>y • v+u := by ext a <;> simp [z,v,act,peg,mul_comm]
      rw [hz']
      simpa using ((hasDerivAt_id' t).smul_const v).add_const u
    intro t ht he
    have hv' : t≠1 := fun he' => RegularRim.of_orbit h₁ _ (he' ▸ he) hw
    have hu := peg_vertical h hz ⟨hx.1.trans_le ht.1,ht.2.lt_of_ne hv'⟩
    change 0<wedge (vel g (act M (peg t)+u)) (act M (1,0))
    rw [k.forward,act_wedge]
    apply mul_pos_of_neg_of_neg hM
    simpa [wedge] using hu
  exact (spin_move (hb.positive hin hu) hw).elim
end Chambers.Wheel
