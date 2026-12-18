import SecUpPressure261

/-! Propagate strict inward disks along the envelope.
At a putative first failure the uniform secant comparison
works directly on an earlier periodic disk. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Up
open Chambers.Affine Wheel
variable {f g : Coeff} {K H : Set Plane} {u t s : ℝ}

def Fence (f : Coeff) (K : Set Plane) :=
  ∃ g H, Guard g H ∧ closure (inner H)⊆closure (inner K) ∧ Enters f g H ∧ RadialPull f H

def Holds (f : Coeff) := ∃ K, Fence f K

theorem Fence.near (h : Fence f K) (hr : Rotor f) : ∀ᶠ g in 𝓝 f,vel g 0=0 → Fence g K := by
  obtain ⟨k,H,hH,hu,he,hp⟩ := h
  filter_upwards [he.near hH,hp.near hH hr] with g he hp hz
  exact ⟨k,H,hH,hu,he,hp hz⟩

theorem Holds.near (h : Holds f) (hr : Rotor f) : ∀ᶠ g in 𝓝 f,vel g 0=0 → Holds g :=
  (h.choose_spec.near hr).mono fun _ hh hz => ⟨_,hh hz⟩

theorem Fence.disk (h : Fence f K) (hr : Rotor f) (hm : 0<tr f 0) (hd : 0<det f 0) (hh : (zeros f).Finite) :
    ∃ H,(field f).PeriodicOrbit H ∧ Guard f H ∧ closure (inner H)⊆closure (inner K) := by
  obtain ⟨k,H,hH,hu,he,hp⟩ := h
  obtain ⟨G,hG,hs,h₀⟩ := hH.pull_orbit hr he hp hm hd hh
  have hg := periodic_guard hr hd hG h₀
  exact ⟨G,hG,hg,(smaller hg hH hs).trans hu⟩

namespace Root
variable (h : Root f)
include h

theorem sharpAt (s t : ℝ) : tr (moved f s t) 0^2<4*det (moved f s t) 0 :=
  sub_pos.mp (h.sharp.trans_eq (still f s t).symm)

theorem det (s t : ℝ) : 0<Chambers.det (moved f s t) 0 := by
  linarith only [h.sharpAt s t,sq_nonneg (tr (moved f s t) 0)]

theorem keeps (hK : Guard f K) (hk : RegularRim f K) (ht : 0<t) (ht' : 2*t<tr f 0) : Fence (W f t) K := by
  let S := {u | u≤0 ∨ Fence (W f u) K}
  have hr (u) : Rotor (W f u) := h.rotor ..
  have hs : ∀ u∈Icc 0 t,u∈S → S∈𝓝 u := by
    intro u hu hU
    rcases hU with he|he
    · have he : u=0 := he.antisymm hu.1
      subst u
      have hh := h.pressing hK hk (le_rfl : (0:ℝ)≤0)
      have hv : Tendsto (fun u : ℝ => (0,u)) (𝓝 0) (𝓝 ((0:ℝ),0)) := tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [hv.eventually hh] with v hv
      rcases le_or_gt v 0 with hl|hp
      · exact .inl hl
      right
      have H := hv hp K (h.begin.symm ▸ hK) Subset.rfl
      change Out (W f 0) (W f v) K at H
      rw [h.begin] at H
      exact ⟨f,K,hK,Subset.rfl,H.enters hK hk,H.pull hK hk⟩
    filter_upwards [(h.contW.tendsto u).eventually (he.near (hr u))] with v hv
    exact .inr (hv (hr _).base)
  by_contra hn
  have hbad : t∉S := fun h => h.elim ht.not_ge hn
  obtain ⟨b,hb,hb',hi⟩ := Base.reaches_boundary ht.le (.inl le_rfl : 0∈S) hbad hs
  have hh := h.pressing hK hk hb.1.le
  have hv : Tendsto (fun u : ℝ => (u,b)) (𝓝[<] b) (𝓝 (b,b)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have h₁ : ∀ᶠ u in 𝓝[<] b,u∈Ioo (0:ℝ) b := Ioo_mem_nhdsLT hb.1
  obtain ⟨u,hu,hp⟩ := (h₁.and (hv.eventually hh)).exists
  have hc : Fence (W f u) K := (hi ⟨hu.1.le,hu.2⟩).resolve_left hu.1.not_ge
  have hm : 0<tr (W f u) 0 := by rw [W,mark];linarith only [ht',hu.2,hb.2]
  obtain ⟨G,hG,hg,hsub⟩ := hc.disk (hr u) hm (h.det ..) (h.finite_gap (h.high u) hu.1.le (h.safe u))
  have he := RegularRim.of_orbit hG
  have ho := hp hu.2 G hg hsub
  exact hb' (.inr ⟨W f u,G,hg,hsub,ho.enters hg he,ho.pull hg he⟩)

theorem survives (hf : Holds f) (ht : 0≤t) (ht' : 2*t<tr f 0) : Holds (W f t) := by
  rcases ht.eq_or_lt with rfl|ht
  · rwa [h.begin]
  have he : Rotor f := by rw [←start f];exact h.rotor ..
  obtain ⟨K,hK,hg,_⟩ := hf.choose_spec.disk he h.mark h.sole.2.1 (Zeros.finite h.inf h.sole.simple)
  exact ⟨K,h.keeps hg (RegularRim.of_orbit hK) ht ht'⟩

end Root
end Chambers.SecPair.Up
