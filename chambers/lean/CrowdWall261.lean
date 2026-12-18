import CrowdGate261

/-! Exclusion of saddle circuits at active marks, by
the biased-guard argument of TestSafe261. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
open Tests (Normal right X Present At)
open Wheel (Safe)
variable {p : Raw} {f : Coeff} {m : Plane}

theorem normal_safe (h : Normal f) (hc : Stable f) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (hd : 0<det f 0) (hp : Present (field f) 0) : Safe f 0 := by
  have ht : tr f 0 ≤ 0 ∧ Node.Focus (jac f 0) ∧
      (((field f).hyperbolicNest 0).Nonempty ∨ (tr f 0=0 ∧ 0 < Hopf.first f 0)) := by
    by_cases he : tr f 0=0
    · refine ⟨he.le,?_,.inr ⟨he,positive h hc he hd⟩⟩
      rw [Node.Focus,trace_jac,determinant_jac,he]
      linarith
    obtain ⟨G,hG,hm⟩ := hp.resolve_left (fun e => he ((field_trace _ _).symm.trans e))
    have hv := test h hc.self_of_nhds he
    have hj := hv.member ((field_eval _ _).trans h.zero) hG hm
    have ha := (hv.2 _ hG hm).1
    rw [field_trace] at ha
    have ho := (occupied_focus (show occupied f 0 from ⟨G,hj.1⟩)).2
    exact ⟨by linarith,by rwa [Node.Focus,trace_jac,determinant_jac],.inl ⟨G,hj⟩⟩
  have hu : ∀ᶠ d in 𝓝[>] (0:ℝ), Wheel.noPair (Wheel.bias f (-d)) := by
    filter_upwards [(Wheel.bias_limit f (-1)).eventually hc,self_mem_nhdsWithin] with d he hp
    rw [neg_one_mul] at he
    have hr := h.biased (-d)
    have ht' : tr (Wheel.bias f (-d)) 0<0 := by rw [Wheel.bias_tr];change 0<d at hp;linarith only [hp,ht.1]
    exact Wheel.unique_of_signed hr.zero (test hr he ht'.ne)
  have hr : Wheel.Rotor f := by
    refine ⟨h.zero,fun u hu => pos_of_mul_pos_right (ht.2.1.sign hu) ?_⟩
    simpa [jac] using h.pole.le
  intro K hK he
  exact (hK.guard hr hd).obstruction he (leading_of_good_infinity hi) hs hd ht.1 hu ht.2.2

theorem safe (h : condition p) (hs : SimpleZeros p.make) (hm : At p.make m) (hy : 0<m.2) : Safe p.make m := by
  have a := Tests.map_right p
  have b := hm.mirror
  apply Safe.rev
  apply Safe.pull a
  rw [Tests.mx_formula]
  have k := Tests.back b.zero (show 0<(X m).2 from hy)
  have c := b.push k
  rw [act_id,add_neg_cancel] at c
  apply Safe.pull k
  rw [act_id,add_neg_cancel]
  exact normal_safe (Tests.normal (p:=right p) hy) (rec_stable h hs hm.zero)
    (Wheel.simple_push k (Wheel.simple_push a (Wheel.simple_rev hs)))
    (mt k.inverse.infinity (mt a.inverse.infinity (Node.neg_infinity h.1.infinity))) c.det c.showUp

theorem condition.opp (h : condition p) : condition (Fence.opp p) := ⟨h.1.opp,h.2.1,h.2.2.opp⟩

theorem low_safe (h : condition p) (hs : SimpleZeros p.make) (hm : At p.make m) (hy : m.2<0) : Safe p.make m := by
  have a := opp_frame p
  rw [neg_one_smul] at a
  apply Safe.rev
  apply Safe.pull a
  apply safe h.opp (Wheel.simple_push a (Wheel.simple_rev hs)) (hm.rev.push a)
  simpa [act,Id2] using neg_pos.mpr hy

theorem angular (h : Oval p) : angularTag p.make=1 := by
  have hd : delta p.make=(1-p.q)^2*(p.B^2+4*(1-p.q)*p.C) := by simp [delta,Binary.delta,Raw.make];ring
  exact ite_eq_right (by change ¬0<delta p.make;rw [hd];exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.gap.le).not_gt)

theorem interior (h : Oval p) (hs : SimpleZeros p.make) (hf : Full p.make) (N : Network p.make) : N.Interior := by
  by_contra he
  obtain ⟨a,b,_,hh,_⟩ := N.polar_zeros h.infinity hs (angular h) he
  apply hf a b
  intro z hz
  change z∈zeros p.make at hz
  rwa [hh] at hz

theorem no_loop (h : condition p) (hs : SimpleZeros p.make) (hm : At p.make m)
    (ha : ∀z,vel p.make z=0 → (tr p.make z)^2<4*det p.make z → Present (field p.make) z) : ¬circuit p.make := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨u,K,hu,hf,hk,hj⟩ := Wheel.anchored_network (interior h.1 hs h.2.2 N) hs h.1.infinity hm.zero hm.det
  rw [Node.Focus,trace_jac,determinant_jac] at hf
  have he : At p.make u := ⟨hu,by linarith only [hf,sq_nonneg (tr p.make u)],ha _ hu hf⟩
  rcases lt_trichotomy u.2 0 with hy|hy|hy
  · exact low_safe h hs he hy K hk hj
  · have hv := congrArg Prod.snd hu
    simp [vel,hom,Raw.make,hy] at hv
    exact h.1.offset.ne' hv
  exact safe h hs he hy K hk hj
end Chambers.Fence.Crowd