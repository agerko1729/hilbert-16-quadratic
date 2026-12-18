import HoldTraced261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
variable {f g : Coeff} {K G : Set Plane}
theorem Rotor.clock_center (h : Rotor f) (hg : (field f).PeriodicOrbit G)
    (hG : ∀p∈G,0≤spin f p) : FourCycles.Surrounds G 0 := by
  obtain ⟨m,⟨hm,_⟩,hc,_⟩ := FourCycles.periodic_orbit_mark hg
  rw [field_eval] at hm
  rcases eq_or_ne m 0 with rfl|h₀
  · exact hc
  exfalso
  let B : Face := ⟨m,h₀⟩
  let step := fun s : ℝ => s • m
  have hd : Continuous step := by unfold step; fun_prop
  have hu : step '' Ici 1 ⊆ connectedComponentIn Gᶜ m := by
    apply (isPreconnected_Ici.image _ hd.continuousOn).subset_connectedComponentIn
      ⟨1,le_rfl,one_smul _ _⟩
    rintro _ ⟨s,hs,rfl⟩ he
    rcases (show 1 ≤ s from hs).eq_or_lt with rfl|ht
    · exact hc.1 (by simpa [step] using he)
    have hp:=h.inner (smul_ne_zero (zero_lt_one.trans ht).ne' h₀) (hG _ he)
      ⟨inv_pos.mpr (zero_lt_one.trans ht),inv_lt_one_of_one_lt₀ ht⟩
    simp only [smul_smul,inv_mul_cancel₀ (zero_lt_one.trans ht).ne',one_smul] at hp
    exact spin_move hp hm
  obtain ⟨M,hM⟩ := (hc.2.isCompact_closure.image B.cont_x).bddAbove
  have ht : 1 ≤ |M|+1 := by linarith [abs_nonneg M]
  have hh := hM (mem_image_of_mem B.X (subset_closure (hu (mem_image_of_mem step ht))))
  have hv (s : ℝ) : B.X (step s)=s := by
    change B.X (s • B.e)=s
    rw [←B.mid,←B.scale,B.x_point,mul_one]
  rw [hv] at hh
  linarith [le_abs_self M]

namespace Deform
variable {L:Deform}
theorem reverse_trap (h : Guard g K) (hr : Rotor f) (he : L.exits f g K) (hp : L.pushes f K)
    (hf : (zeros f).Finite) (hd : 0<det f 0) (ht : tr f 0<0) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ L.disk K ∧ FourCycles.Surrounds G 0 := by
  obtain ⟨v,hv,hroot⟩:=has_root f
  have hh:Continuous (fun t:ℝ=>L.R (t • v)):=by have:=L.contR;fun_prop
  have h₀:L.R ((0:ℝ) • v)∈inner K:=by rw [zero_smul,L.zero];exact h.origin
  have hmem:∀ᶠ t in 𝓝[>] (0:ℝ),L.R (t • v)∈inner K:=
    ((hh.tendsto 0).mono_left nhdsWithin_le_nhds).eventually ((inner_open h.finiteSize.isClosed).eventually_mem h₀)
  have hrpos : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
  obtain ⟨r,hr',hm⟩ := (hrpos.and hmem).exists
  let q:=r • v
  have ha:0<spin f q:=by
    rw [show q=r • v from rfl,hr.scale,hroot,mul_zero,add_zero]
    exact mul_pos (sq_pos_of_pos hr') (hr.rot _ hv)
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have hh : affine (z 0)=q := by rw [hz,affine_up]
  have hn : Chambers.compact f (z 0) ≠ 0 := fun he => spin_move ha (hh ▸ (finite_zero hw.ne' he).2)
  have hT := hz'.trajectory hn
  have hk (t : ℝ) (ht : t≤0) := subset_closure (he.run h hT hw (hh.symm ▸ hm) ht)
  have hy : vel (-f) 0=0 ∧ 0<det (-f) 0 ∧ 0<tr (-f) 0 := by
    rw [Node.neg_vel,Node.neg_det,Node.neg_tr,hr.base,neg_zero]; exact ⟨rfl,hd,neg_pos.mpr ht⟩
  obtain ⟨a,ha',hu⟩ := energy_floor hy (reverseTrack hT) (by simpa using hw)
  let S := L.disk K ∩ {p | 0 ≤ spin f p} ∩ {p | a ≤ Collar.energy (-f) 0 p}
  have hc : Continuous (Collar.energy (-f) 0) := by
    unfold Collar.energy Collar.metric Collar.dot act;fun_prop
  have hs : Box f S := ⟨hr,((L.proper _ h.compact_inner).inter_right (isClosed_le continuous_const
    (spin_cont f))).inter_right (isClosed_le continuous_const hc),by
      intro p hp' he
      have hh := hp.sole hp'.1.1 he
      have hx : a ≤ Collar.energy (-f) 0 0 := hh ▸ hp'.2
      simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at hx
      exact ha'.not_ge hx,fun _ h => h.1.2⟩
  have hu' (t : ℝ) (ht : t≤0) : affine (z t) ∈ S := by
    refine ⟨⟨hk t ht,(hp.speed hr hT hw (hh.symm ▸ ha) hk ht).le⟩,?_⟩
    change a≤Collar.energy (-f) 0 (affine (z t))
    simpa only [neg_neg] using hu (-t) (neg_nonneg.mpr ht)
  obtain ⟨G,hg,hG⟩ := hs.backward hf hT hw hu'
  exact ⟨G,hg,fun _ hx => (hG hx).1.1,hr.clock_center hg (fun _ hx=>(hG hx).1.2)⟩
end Deform
end Chambers.Wheel