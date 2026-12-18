import SecProtect261
import SecTwist261

/-! The earlier orbit supplies a strict guard at every point
on the moving angular wall. Its bounded preimage works for
all sufficiently small perturbations of that point. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
open Chambers.Affine Node.Elliptic Wheel
variable {m : Motion} {s d : ℝ} {f : Coeff}

def Road.lens (h : m.Road s) : AngleMap where
  R := m.swap s 0
  I := m.swap 0 s
  RI := swap_inv h.first h.last
  IR := swap_inv h.last h.first
  contR := swap_cont h.last h.first
  contI := swap_cont h.first h.last
  scale := swap_scale h.last h.first
  smooth _ hp := Map.back_smooth contDiffAt_const contDiffAt_const contDiffAt_const
    (Map.smooth contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id h.last hp)
    h.first (Map.nonzero h.last hp)
  linear _ hp := (swap_linear h.last h.first hp).1

theorem Road.protected (h : m.Road s) (hd : d≤m.D 0) (hf : Hopf.approaches f (m.model 0 d))
    (ho : (field f).cycles.encard=1) :
    ∀ᶠ G in 𝓝 (m.model s (m.D s)), vel G 0=0 → Protected G := by
  let g := m.model 0 d
  let k := m.model s (m.D s)
  let q := leftPair g clockwise
  let L := twist g
  have hs : Sole g := h.first.sole d
  have hr : Rotor g := rotor ..
  have hl : LeadingRegular g := h.first.leading d
  have hv : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 g) := by
    simpa [L,twist,mix_zero] using ((mix_cont g q).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,ht,ht',ha,hg,hg'⟩ := (eventually_mem_nhdsWithin.and ((h.strict hd).and
    (hv.eventually (hf.and ((hs.near hl).and hr.near))))).exists
  have hz : vel (L t) 0=0 := by simp [L,twist_vel,act_zero,hs.1]
  have he : tr (L t) 0>0 := by
    have h₁ : tr (L t) 0=tr g 0+t*tr q 0 := by simp [L,twist,q,Wheel.mix,tr];ring
    have h₂ : tr q 0=initial g (1,0)+initial g (0,1) := by
      rw [←trace_jac,show q=leftPair g clockwise from rfl,Node.jac_left]
      simp [compose,trace,clockwise,act,initial,wedge]
    have h₃ : tr g 0=0 := (origin ..).2.1
    rw [h₁,h₂,h₃,zero_add]
    exact mul_pos ht (add_pos (hr.rot _ (by simp)) (hr.rot _ (by simp)))
  have hj := ha ⟨hz,he⟩
  have h₁ := one_at hj (hg hz) ho
  obtain ⟨K,hK,_,hs'⟩ := occupied_iff.mpr (h₁.trans_ne one_ne_zero)
  have hG := periodic_guard (hg' hz) (hg hz).2.1 hK.1 hs'
  have hm := RegularRim.of_orbit hK.1
  obtain ⟨he,hp⟩ := h.lens.strict (g:=k) hG hm ht'
  exact AngleMap.protects hG (rotor ..) he hp (h.last.sole _) (h.last.leading _)

def moved (m : Motion) (z : ℝ × ℝ) := m.model z.2 (m.D z.2-z.1)
theorem moved_cont (m : Motion) : Continuous m.moved :=
  continuousS (m.cA.comp continuous_snd) (m.cB.comp continuous_snd) (m.cH.comp continuous_snd)
    ((m.cD.comp continuous_snd).sub continuous_fst)

theorem Road.uniform (h : m.Road s) (hd : d≤m.D 0) (hf : Hopf.approaches f (m.model 0 d))
    (ho : (field f).cycles.encard=1) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ t∈Icc 0 s, 0<m.D t-ε ∧ Protected (m.moved (ε,t)) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have he : m.Road t := ⟨ht.1,fun u hu => h.2 u ⟨hu.1,hu.2.trans ht.2⟩⟩
  have hp := he.protected hd hf ho
  have hm : Tendsto m.moved (𝓝 (0,t)) (𝓝 (m.model t (m.D t))) := by
    simpa only [moved,sub_zero] using m.moved_cont.tendsto (0,t)
  have hh : Continuous (fun z : ℝ × ℝ => m.D z.2-z.1) := (m.cD.comp continuous_snd).sub continuous_fst
  have hv : 0<m.D t-0 := by simpa using (h.2 _ ht).1.trace
  filter_upwards [hm.eventually hp,hh.continuousAt.eventually_const_lt hv] with z hp hh
  exact ⟨hh,hp (origin ..).1⟩

end Chambers.SecWeak.Contact.Motion
