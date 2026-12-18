import SctAccess261
import SecForward261

/-! A strict inward barrier propagates through a non-strict
    forward motion by a small clockwise rotation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f g k : Coeff}

theorem Trap.near (h : Trap g) (hr : Rotor g) : ∀ᶠ k in 𝓝 g, vel k 0=0 → Trap k := by
  obtain ⟨f,K,hf,he,hp⟩ := h
  filter_upwards [he.near hf,hp.near hf hr] with k he hp hk
  exact ⟨f,K,hf,he,hp hk⟩

theorem Trap.birth (h : Trap g) (hr : Rotor g) (hl : LeadingRegular g) (hs : SimpleZeros g)
    (hd : 0<det g 0) : ∀ᶠ k in 𝓝 g, k∈Hopf.plus → Tests.Forced k 0 := by
  obtain ⟨f,K,hf,he,hp⟩ := h
  have hm : ∀ᶠ k in 𝓝 g, k∈Hopf.plus → ∃ G, (field k).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 := by
    filter_upwards [he.near hf,hp.near hf hr,hr.near,nearby hl hs hd] with k he hp hr hh hk
    obtain ⟨G,hG,_,ha⟩ := hf.pull_orbit (hr hk.1) he (hp hk.1) hk.2 hh.2 hh.1
    exact ⟨G,hG,ha⟩
  have ht : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
  filter_upwards [eventually_eventually_nhds.mpr hm] with k hh hk
  filter_upwards [hh,ht.continuousAt.eventually_const_lt hk.2] with y hy ht hz
  exact hy ⟨hz,ht⟩

theorem Trap.motion (h : Trap g) (hr : Rotor g) (hl : LeadingRegular g) (hs : SimpleZeros g)
    (hd : 0<det g 0) (htr : 0≤tr g 0) (hk : Rotor k) (ha : Advance g k) : Trap k := by
  let q := leftPair k clockwise
  let L := Wheel.mix g q
  have hv : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 g) := by
    simpa [L,mix_zero] using ((mix_cont g q).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,ht,hb,hr',hd⟩ := (eventually_mem_nhdsWithin.and
    (hv.eventually ((h.birth hr hl hs hd).and (hr.near.and (nearby hl hs hd))))).exists
  have hz : vel (L t) 0=0 := by simp [L,q,mix_vel,SaddleForm.vel_left,act_zero,hr.base,hk.base]
  have he : tr (L t) 0>0 := by
    have h₁ : tr (L t) 0=tr g 0+t*tr q 0 := by simp [L,Wheel.mix,tr];ring
    have h₂ : tr q 0=initial k (1,0)+initial k (0,1) := by
      rw [←trace_jac,show q=leftPair k clockwise from rfl,jac_left]
      simp [compose,trace,clockwise,act,initial,wedge]
    rw [h₁,h₂]
    exact add_pos_of_nonneg_of_pos htr (mul_pos ht (add_pos (hk.rot _ (by simp)) (hk.rot _ (by simp))))
  obtain ⟨K,hK,hs'⟩ := (hb ⟨hz,he⟩).self_of_nhds hz
  have hv : Turns (L t) k := strict ha ht
  have hG := periodic_guard (hr' hz) hd.2 hK hs'
  have hm := RegularRim.of_orbit hK
  exact ⟨_,K,hG,hv.enters hm,hv.pull hG hm⟩

end Chambers.Node.Elliptic
namespace Chambers.Sct.Base
open Wheel
open Node.Elliptic (Trap)
variable {P : Base}

theorem Valid.trapped (v : P.Valid) (hd : 0≤P.d) (h : Trap P.W) : P.Supported := by
  have hs := v.gap.sole (-P.d)
  have hh := h.birth (SecWeak.rotor ..) (v.gap.leading _) hs.simple hs.2.1
  have hl : Tendsto (P.F 0) (𝓝[>] (0:ℝ)) (𝓝 P.W) := by
    rw [←P.start 0];exact ((P.continuousF 0).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,hf⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 (P.stop 0) from Ioo_mem_nhdsGT (v.size 0)).and
    (hl.eventually hh)).exists
  apply v.forced ht
  · rw [flow];have hk:=v.slope;have ht:=ht.1;simp only [sub_zero];positivity
  apply hf
  refine ⟨P.origin _ _,?_⟩
  rw [mark];have ht:=ht.1;positivity

theorem Valid.propagate (v : P.Valid) (h : Trap P.W) {d : ℝ} (hd : d≤P.d) :
    Trap (SecWeak.S P.a P.b (-P.h) (-d)) := by
  have hs := v.gap.sole (-P.d)
  exact h.motion (SecWeak.rotor ..) (v.gap.leading _) hs.simple hs.2.1
    (SecWeak.origin ..).2.1.ge (SecWeak.rotor ..) (v.gap.turn (neg_le_neg hd))

end Chambers.Sct.Base
