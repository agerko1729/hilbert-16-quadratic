import SecOuter261
import WheelRadial261

/-! Inward radial motion of a saddle network. The rim
vertices are included by differentiating angular speed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
variable {f g k : Coeff} {K H : Set Plane} {z : ℝ → Space} {p : Plane} {t : ℝ}

theorem Out.spin (ho : Out g f K) (hp : p∈closure (inner K)) : spin g p=spin f p := by
  obtain ⟨r,_,he⟩ := ho _ hp
  simp [Wheel.spin,he,wedge];ring

theorem Out.inner_move (ho : Out g f K) (h : Guard g K)
    (hp : p∈closure (inner K)) (hn : p≠0) : vel f p≠0 := by
  intro he
  have hi : Wheel.spin g p=0 := by rw [ho.spin hp];simp [Wheel.spin,wedge,he]
  rcases h.closure_cases hp with ha|ha
  · exact (h.positive ha hn).ne' hi
  have hh := (h.moving ha).resolve_left (not_lt.mpr hi.le)
  obtain ⟨r,hr,hv⟩ := ho _ hp
  rw [he,hh,zero_add] at hv
  exact smul_ne_zero hr.ne' hn hv.symm

theorem Out.past (ho : Out g f K) (h : Guard g K) (hf : Rotor f)
    (hz : Trajectory f z) (hw : 0<(z t).2) (hp : affine (z t)∈rim K) :
    ∀ᶠ u in 𝓝[<] t, affine (z u) ∉ closure (inner K) := by
  obtain ⟨r,hr,he⟩ := ho _ (Guard.rim_closure hp)
  rcases h.moving hp with hs|hs
  · obtain ⟨v,c,hc,hv,ht,hu⟩ := h.cross_value hf hz hw hp (spin_move hs)
    have hd : wedge (vel f (affine (z t))) (vel g (affine (z t)))= -r*Wheel.spin g (affine (z t)) := by
      simp [Wheel.spin,he,wedge];ring
    rw [hd] at ht
    have ha := eventually_nhdsWithin_sign_eq_of_deriv_neg
      (ht.trans_lt (mul_neg_of_pos_of_neg hc (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hs))) hv
    filter_upwards [ha.filter_mono nhdsWithin_le_nhds,hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u ha hu hh hx
    rw [sign_pos (sub_pos.mpr (show u<t from hh))] at ha
    exact (sign_eq_one_iff.mp ha).not_ge (hu hx)
  have hv : vel f (affine (z t))= -r • affine (z t) := by
    rw [hs] at he
    rw [neg_smul];exact eq_neg_of_add_eq_zero_left he.symm
  have he : Wheel.spin f (affine (z t))=0 := by simp [Wheel.spin,hv,wedge];ring
  have ht := (spin_d hf hz hw he hv).neg
  have hh : deriv (fun u => -Wheel.spin f (affine (z u))) t<0 := by
    change deriv (-(fun u => Wheel.spin f (affine (z u)))) t<0
    rw [ht.deriv,neg_neg]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw (neg_neg_of_pos hr)) (hf.rot _ (h.nonzero hp.1))
  have ha := eventually_nhdsWithin_sign_eq_of_deriv_neg hh (neg_eq_zero.mpr he)
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u ha hu hx
  rw [sign_pos (sub_pos.mpr (show u<t from hu))] at ha
  exact (neg_pos.mp (sign_eq_one_iff.mp ha)).not_ge ((ho.spin hx) ▸ h.closed_spin hx)

theorem Out.pull_shell (ho : Out g f K) (h : Guard g K) (hf : Rotor f)
    (b : Guard k H) (he : Exits f k H) (hfin : (zeros f).Finite)
    (hp : p∈inner K) (hm : p∉inner H) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ (inner H)ᶜ ∧ FourCycles.Surrounds G 0 := by
  let S := closure (inner K) ∩ (inner H)ᶜ
  have hs : Box f S := ⟨hf,h.compact_inner.inter_right (inner_open b.finiteSize.isClosed).isClosed_compl,
    fun _ hx => ho.inner_move h hx.1 (fun e => hx.2 (e.symm ▸ b.origin)),
    fun _ hx => (ho.spin hx.1) ▸ h.closed_spin hx.1⟩
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have hh : affine (z 0)=p := by rw [hz,affine_up]
  have hn : compact f (z 0) ≠ 0 := fun e => ho.inner_move h (subset_closure hp)
    (fun e => hm (e.symm ▸ b.origin)) (hh ▸ (finite_zero hw.ne' e).2)
  have hT := hz'.trajectory hn
  have ht (t) (ht : 0≤t) : affine (z t)∈inner K :=
    no_exit (x:=affine ∘ z) (inner_open h.finiteSize.isClosed) (affine_cont hT hw)
      (fun u hc hn => ho.past h hf hT (hT.height_pos hw u) ((h.closure_cases hc).resolve_left hn)) (by rwa [comp_apply,hh]) ht
  have hS : ∀ᶠ t in atTop, affine (z t)∈S := by
    filter_upwards [eventually_ge_atTop 0] with u hu
    exact ⟨subset_closure (ht _ hu),fun hg => hm (hh ▸ b.run_exit hf hT he (hT.height_pos hw _) hg hu)⟩
  obtain ⟨G,hG,hG'⟩ := hs.forward hfin hT hw hS
  exact ⟨G,hG,fun _ hx => (hG' hx).2,h.center (fun _ hx => (hG' hx).1) hG
    (fun _ hx he => Classical.byContradiction fun hn => ho.inner_move h (subset_closure hx) hn he)⟩

end Chambers.Wheel
