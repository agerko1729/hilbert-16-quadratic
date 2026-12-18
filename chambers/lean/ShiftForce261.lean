import ShiftGuard261
import EllipticForce261
import WeakRetain261

/-! Strictify a weak inward comparison by a transverse
perturbation of the earlier field. Its orbit persists in
the open set of validity of the comparison. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K O : Set Plane}

theorem Guard.orbit_rim (h : Guard f K) (he : (field f).PeriodicOrbit K) : K ⊆ rim K := by
  obtain ⟨z,T,hz,hK⟩ := Lift.of_periodic he
  have hk := lift_eq hK
  obtain ⟨r,_,hr⟩ := h.point (p:=(1,0)) (by simp)
  obtain ⟨t,ht⟩ := hk.symm.subset hr.1
  have hm := h.rim_invariant hz.toTrajectory (hz.interior t) (show affine (z t) ∈ rim K by
    change (affine ∘ z) t ∈ rim K;rw [ht];exact hr)
  intro p hp
  obtain ⟨v,rfl⟩ := hk.symm.subset hp
  exact hm v

theorem Guard.local_force (hf : Guard f K) (he : RegularRim f K) (hr : Rotor g)
    (ht : 0<tr g 0) (hd : 0<det g 0) (hs : SimpleZeros g) (hl : LeadingRegular g)
    (hw : ∀ p ∈ closure (inner K), p ≠ 0 → 0 < wedge (vel f p) (vel g p)) : Tests.Forced g 0 := by
  have ha : Enters g f K := fun p hp => hw _ (Guard.rim_closure hp) (hf.nonzero hp.1)
  have hb : RadialPull g K := by
    intro p hp hn r hv
    have hs := he.strict hf hp hn
    have ht := hw p hp hn
    rw [hv,wedge_scale₂,wedge_flip] at ht
    exact neg_of_mul_pos_left ht (neg_nonpos.mpr hs.le)
  have h₁ : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
  have h₂ : Continuous (fun g => det g 0) := by unfold det;fun_prop
  filter_upwards [ha.near hf,hb.near hf hr,hr.near,Zeros.leading_persists hl,Zeros.simple_persists hl hs,
    h₁.continuousAt.eventually_const_lt ht,h₂.continuousAt.eventually_const_lt hd] with G ha hb hg hl hs ht hd hz
  obtain ⟨Q,hQ,_,hsub⟩ := hf.pull_orbit (hg hz) ha (hb hz) ht hd (Zeros.finite hl.1 hs)
  exact ⟨Q,hQ,hsub⟩

def retreat (f g : Coeff) (t : ℝ) := mix f (leftPair g ((0,-1),(1,0))) t
theorem retreat_vel (f g : Coeff) (t : ℝ) (q : Plane) :
    vel (retreat f g t) q = vel f q + t • ((vel g q).2,-(vel g q).1) := by
  simp [retreat,mix_vel,SaddleForm.vel_left,act]

theorem forced_on (hf : Rotor f) (hu : f ∈ U) (ho : occupied f 0) (hd' : 0<det f 0)
    (hr : Rotor g) (ht : 0<tr g 0) (hd : 0<det g 0) (hs : SimpleZeros g) (hl : LeadingRegular g)
    (hO : IsOpen O) (hc : ∀ q ∈ O, ∀ t ∈ Ioc (0:ℝ) 1, t • q ∈ O)
    (hv : ∀ K ∈ (field f).nest 0, K ⊆ O)
    (he : ∀ p ∈ O, (vel g p=0 → vel f p=0) ∧ 0 ≤ wedge (vel f p) (vel g p)) : Tests.Forced g 0 := by
  have hi := Hopf.nest_in (nonneutral hu) hO hv
  have hm : Tendsto (retreat f g) (𝓝[>] (0:ℝ)) (𝓝 f) := by
    unfold retreat
    simpa only [mix_zero] using ((mix_cont f (leftPair g ((0,-1),(1,0)))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hdet : Continuous (fun f => det f 0) := by unfold det;fun_prop
  obtain ⟨t,hp,hrot,hdet,hh⟩ := (eventually_mem_nhdsWithin.and
    ((hm.eventually hf.near).and ((hm.eventually (hdet.continuousAt.eventually_const_lt hd')).and
    ((hm.prodMk_nhds tendsto_const_nhds).eventually hi)))).exists
  change 0<t at hp
  let k := retreat f g t
  have h₀ : vel k 0=0 := by simp [k,retreat_vel,hf.base,hr.base,show ((0,0):Plane)=0 from rfl]
  obtain ⟨K,⟨hK,_⟩,hk⟩ := encard_pos.mp ((encard_pos.mpr ho).trans_le (hh h₀))
  have hb := periodic_guard (hrot h₀) hdet hK.1.1 hK.2.2
  have ha := RegularRim.of_orbit hK.1.1
  apply hb.local_force ha hr ht hd hs hl
  intro p hx hn
  have hmem : p ∈ O := by
    obtain ⟨v,hv,r,hr,rfl⟩ := hb.chord hx hn
    exact hc v (hk hv.1) r hr
  obtain ⟨hz,hsgn⟩ := he p hmem
  have hmove : vel g p ≠ 0 := by
    intro h'
    have hu := spin_move (ha.strict hb hx hn)
    apply hu
    change vel k p = 0
    simp [k,retreat_vel,h',hz h',show ((0,0):Plane)=0 from rfl]
  have heq : wedge (vel k p) (vel g p) = wedge (vel f p) (vel g p)+t*Affine.sq (vel g p) := by
    simp [k,retreat_vel,wedge,Affine.sq];ring
  exact heq.symm ▸ add_pos_of_nonneg_of_pos hsgn (mul_pos hp (sq_pos hmove))

theorem Rail.forced (b : Rail f) (hf : Rotor f) (hu : f ∈ Chambers.U)
    (ho : occupied f 0) (hd' : 0<det f 0)
    (hr : Rotor g) (ht : 0<tr g 0) (hd : 0<det g 0) (hs : SimpleZeros g) (hl : LeadingRegular g)
    {t : ℝ} (ht' : 0 ≤ t) (hm : Rail.Shift g f t) : Tests.Forced g 0 := by
  apply forced_on hf hu ho hd' hr ht hd hs hl (isOpen_lt continuous_const b.contL (f:=fun _ => 0))
  · intro q hq s hp
    change 0 < b.L q at hq
    change 0 < b.L (s • q)
    have he : b.L (s • q) = s*b.L q+(1-s)*b.b := by simp [Rail.L,Rail.S];ring
    rw [he]; exact add_pos_of_pos_of_nonneg (mul_pos hp.1 hq) (mul_nonneg (sub_nonneg.mpr hp.2) b.width.le)
  · intro K hK x hx
    have h := periodic_guard hf hd' hK.1.1 hK.2.2
    have hh := RegularRim.of_orbit hK.1.1
    have hk := h.orbit_rim hK.1.1 hx
    exact b.moving_pos h (fun p hp he => (hh p hp he).elim) (Guard.rim_closure hk) (hh x hk)
  intro p hp
  change 0 < b.L p at hp
  have hg : vel g p = vel f p - (0,t*p.2) := eq_sub_of_add_eq (hm p).symm
  have hv : wedge (vel f p) (vel g p) = t*b.c*p.2^2*b.L p := by
    rw [hg];simp [wedge,b.field,Rail.L,Rail.S];ring
  refine ⟨?_,hv.symm ▸ mul_nonneg (mul_nonneg (mul_nonneg ht' b.scale.le) (sq_nonneg _)) hp.le⟩
  intro he
  have ha : vel f p = (0,t*p.2) := by rw [hm p,he,zero_add]
  have h₁ := (b.field p).symm.trans (congrArg Prod.fst ha)
  have h₂ := (mul_eq_zero.mp h₁).resolve_right hp.ne'
  have h₃ := (mul_eq_zero.mp h₂).resolve_left (neg_ne_zero.mpr b.scale.ne')
  rw [ha,h₃,mul_zero];rfl
end Chambers.Wheel
