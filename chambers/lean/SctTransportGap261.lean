import SctTurnGap261

/-! Transport of the outer barrier on a
    constant-mass deformation. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Variation
open Motion (twist twist_vel)
open Chambers.Affine Node.Elliptic Wheel
variable {m : Variation} {s d : ℝ} {f : Coeff}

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

theorem Road.protected (h : m.Road s) (hd : d≤m.D 0) (hb : Trap (m.model 0 d)) :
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
  have hf := hb.birth hr hl hs.simple hs.2.1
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
  obtain ⟨K,hK,hs'⟩ := (ha ⟨hz,he⟩).self_of_nhds hz
  have hG := periodic_guard (hg' hz) (hg hz).2.1 hK hs'
  have hm := RegularRim.of_orbit hK
  obtain ⟨he,hp⟩ := h.lens.strict (g:=k) hG hm ht'
  exact AngleMap.protects hG (rotor ..) he hp (h.last.sole _) (h.last.leading _)

theorem Road.trapped (h : m.Road s) (hb : Trap (m.model 0 (m.D 0))) : Trap (m.model s (m.D s)) := by
  let g := m.model s (m.D s)
  have hr : Rotor g := rotor ..
  have hs : Sole g := h.last.sole _
  have hl : LeadingRegular g := h.last.leading _
  obtain ⟨B,_,_,hp⟩ := (h.protected le_rfl hb).self_of_nhds hr.base
  obtain ⟨d,hd,hp,hv⟩ := (eventually_mem_nhdsWithin.and
    ((bias_limit g 1).eventually (hp.and (hs.near hl)))).exists
  simp only [one_mul] at hp hv
  have hh := hr.biased d
  have ht : 0<tr (bias g d) 0 := by rw [bias_tr,show tr g 0=0 from (origin ..).2.1,zero_add];exact mul_pos two_pos hd
  obtain ⟨K,hK,_⟩ := hp ⟨hh.base,ht⟩
  have hv := hv hh.base
  have hn := periodic_guard hh hv.2.1 hK (hv.surrounds _ hK)
  have hm := RegularRim.of_orbit hK
  have ho : Out (bias g d) g K := fun p _ => ⟨d,hd,bias_vel ..⟩
  exact ⟨_,_,hn,ho.enters hn hm,ho.pull hn hm⟩

end Chambers.SecWeak.Contact.Variation

namespace Chambers.Sct.Constrict
open Wheel Chambers.Affine
open Node.Elliptic (Related Trap Sole)
open SecWeak.Contact (Variation)
variable {f g : Coeff}

theorem Route.store (h : Route g) (hh : Trap g) : Stored g := by
  refine ⟨h,?_,hh⟩
  intro he
  obtain ⟨K,hK,hs⟩ := h.sole.network h.rotor h.inf (by rw [h.leading];norm_num) he
  have ha : Advance g g := ⟨fun _ => (wedge_fixed _).ge,fun _ h => h⟩
  have hl := leading_of_good_infinity h.inf
  have ho : ∀ᶠ t in 𝓝[>] (0:ℝ), Inside (bias g (2*t)) K := by
    filter_upwards [self_mem_nhdsWithin,(bias_limit g 2).eventually
      ((hh.birth h.rotor hl h.sole.simple h.sole.2.1).and (nearby hl h.sole.simple h.sole.2.1))]
      with t ht hh
    have hz := (h.rotor.biased (2*t)).base
    have ht' : 0<tr (bias g (2*t)) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos h.trace (mul_pos two_pos (mul_pos two_pos ht))
    obtain ⟨H,hH,hm⟩ := (hh.1 ⟨hz,ht'⟩).self_of_nhds hz
    exact inside hK hs ha h.rotor hh.2.2 hH hm
  obtain ⟨t,ht,⟨hl,hs,hn⟩,H,hH,hR,p,hp,hp',hv⟩ := (eventually_mem_nhdsWithin.and ((h.excluded.thin h.sole h.inf h.trace).and ho)).exists
  rw [bias_spin] at hv
  have ht' : 0<tr (bias g t) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos h.trace (mul_pos two_pos ht)
  exact hn (ha.conflict_tilt hK ht hH hR hp hp' hv h.rotor ht' hl hs.simple hs.2.1)

theorem through {m : Variation} {s : ℝ} (h : m.Road s)
    (hh : ∀ t∈Icc 0 s,Route (m.model t (m.D t)))
    (he : Related f (m.model 0 (m.D 0)) ∧ Stored (m.model 0 (m.D 0))) :
    Related f (m.model s (m.D s)) ∧ Stored (m.model s (m.D s)) := by
  let F := fun t => m.model t (m.D t)
  have hc : Continuous F := SecWeak.continuousS m.cA m.cB m.cH m.cD
  have hv : ∀ t∈Icc 0 s, Stored (F t) := by
    intro t ht
    have hr : m.Road t := ⟨ht.1,fun x hx => h.2 _ ⟨hx.1,hx.2.trans ht.2⟩⟩
    exact (hh _ ht).store (hr.trapped he.2.trap)
  refine ⟨wall he.1 (isPreconnected_Icc.image _ hc.continuousOn) ?_
    (mem_image_of_mem F (left_mem_Icc.mpr h.1)) (mem_image_of_mem F (right_mem_Icc.mpr h.1)),hv _ (right_mem_Icc.mpr h.1)⟩
  rintro _ ⟨t,ht,rfl⟩;exact (hv _ ht).localClass
end Chambers.Sct.Constrict
