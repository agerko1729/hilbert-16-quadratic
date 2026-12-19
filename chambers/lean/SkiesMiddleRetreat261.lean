import SkiesMiddleDry261
import SecLarger261

/-! A comparison with isolated tangencies, including a
possible saddle on the boundary, yields a contracting
detuning trapped in a shell. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
variable {f g k : Coeff} {K H : Set Plane} {z : ℝ → Space} {p : Plane} {r t : ℝ}
structure Retreat (f g : Coeff) : Prop where
  wedge : ∀ p, Affine.wedge (vel f p) (vel g p)≤0
  zero : ∀ p, vel g p=0 → vel f p=0

theorem Retreat.pull (h : Retreat f g) (hg : Guard g K) (hd : 0<r) : RadialPull (bias f (-r)) K := by
  intro p hp hn s hv
  by_cases hz : vel g p=0
  · rw [bias_vel,h.zero _ hz,zero_add] at hv
    exact (smul_left_injective ℝ hn hv) ▸ neg_neg_of_pos hd
  have hs : 0<spin g p := by
    rcases hg.closure_cases hp with hp|hp
    · exact hg.positive hp hn
    exact (hg.moving hp).resolve_right hz
  have hw : Affine.wedge (vel (bias f (-r)) p) (vel g p)<0 := by
    rw [biased_wedge];exact add_neg_of_nonpos_of_neg (h.wedge _) (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hs)
  rw [hv,wedge_scale₁] at hw
  exact neg_of_mul_neg_left hw hs.le

theorem Retreat.past (ho : Retreat f g) (h : Guard g K) (hr : 0<r)
    (hf : Rotor (bias f (-r))) (hz : Trajectory (bias f (-r)) z) (hw : 0<(z t).2) (hp : affine (z t)∈rim K) :
    ∀ᶠ u in 𝓝[<] t, affine (z u) ∉ closure (inner K) := by
  rcases h.moving hp with hs|hs
  · obtain ⟨v,c,hc,hv,ht,hu⟩ := h.cross_value hf hz hw hp (spin_move hs)
    have hd : Affine.wedge (vel (bias f (-r)) (affine (z t))) (vel g (affine (z t)))<0 := by
      rw [biased_wedge]
      exact add_neg_of_nonpos_of_neg (ho.wedge _) (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hs)
    have ha := eventually_nhdsWithin_sign_eq_of_deriv_neg
      (ht.trans_lt (mul_neg_of_pos_of_neg hc hd)) hv
    filter_upwards [ha.filter_mono nhdsWithin_le_nhds,hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u ha hu hh hx
    rw [sign_pos (sub_pos.mpr (show u<t from hh))] at ha
    exact (sign_eq_one_iff.mp ha).not_ge (hu hx)
  have hv : vel (bias f (-r)) (affine (z t))= -r • affine (z t) := by rw [bias_vel,ho.zero _ hs,zero_add]
  have he : Wheel.spin g (affine (z t))=0 := by simp [Wheel.spin,hs,Affine.wedge]
  have hd : Differentiable ℝ (Wheel.spin g) := by unfold Wheel.spin vel hom Affine.wedge;fun_prop
  have ht := ((hd _).hasFDerivAt.comp_hasDerivAt t (hz.affine_rate hw.ne')).neg
  simp only [comp_apply] at ht
  rw [hv,smul_smul,h.toRotor.spin_turn _ _ he] at ht
  have hh : deriv (fun u => -Wheel.spin g (affine (z u))) t<0 := by
    change deriv (-(Wheel.spin g ∘ affine ∘ z)) t<0
    rw [ht.deriv,neg_neg]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw (neg_neg_of_pos hr)) (h.rot _ (h.nonzero hp.1))
  have ha := eventually_nhdsWithin_sign_eq_of_deriv_neg hh (neg_eq_zero.mpr he)
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u ha hu hx
  rw [sign_pos (sub_pos.mpr (show u<t from hu))] at ha
  exact (neg_pos.mp (sign_eq_one_iff.mp ha)).not_ge (h.closed_spin hx)

theorem Retreat.shell {g₀ : Coeff} (ho : Retreat g₀ g) (hd : 0<r) (h : Guard g K)
    (hr : Rotor (bias g₀ (-r))) (b : Guard k H) (hi : Exits (bias g₀ (-r)) k H)
    (hf : (zeros (bias g₀ (-r))).Finite) {q : Plane} (hm : q∈inner K) (hout : q∉inner H)
    (ha : 0<spin (bias g₀ (-r)) q) :
    ∃ G, (field (bias g₀ (-r))).PeriodicOrbit G ∧ G ⊆ (inner H)ᶜ ∧ FourCycles.Surrounds G 0 := by
  let f := bias g₀ (-r)
  have hp := ho.pull h hd
  let S := (closure (inner K) ∩ (inner H)ᶜ) ∩ {p | 0 ≤ spin f p}
  have hs : Box f S := ⟨hr,(h.compact_inner.inter_right (inner_open b.finiteSize.isClosed).isClosed_compl).inter_right
    (isClosed_le continuous_const (spin_cont f)),fun _ hx he =>
      hx.1.2 ((hp.sole hx.1.1 he).symm ▸ b.origin),fun _ h => h.2⟩
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have hh : affine (z 0)=q := by rw [hz,affine_up]
  have hn : compact f (z 0) ≠ 0 := fun he => spin_move ha (hh ▸ (finite_zero hw.ne' he).2)
  have hT := hz'.trajectory hn
  have hk (t : ℝ) (ht : 0≤t) : affine (z t)∈closure (inner K) := subset_closure
    (no_exit (x:=affine ∘ z) (inner_open h.finiteSize.isClosed) (affine_cont hT hw)
      (fun u hc hn => ho.past h hd hr hT (hT.height_pos hw u) ((h.closure_cases hc).resolve_left hn)) (by rwa [comp_apply,hh]) ht)
  have hu (t : ℝ) (ht : 0≤t) : affine (z t) ∈ S := by
    refine ⟨⟨hk t ht,fun he => hout ?_⟩,(hp.speed hr hT hw (hh.symm ▸ ha) hk ht).le⟩
    rw [←hh]
    exact b.run_exit hr hT hi (hT.height_pos hw t) he ht
  obtain ⟨G,hg,hG⟩ := hs.forward hf hT hw ((eventually_ge_atTop 0).mono hu)
  exact ⟨G,hg,fun _ hx => (hG hx).1.2,h.center (fun _ hx => (hG hx).1.1) hg
    fun _ ht => hp.sole (subset_closure ht)⟩

end Chambers.Wheel