import Complete261
import Source261
import Chord261
import CompactCycles261

/-!
# The inner radial boundary of an invariant set

The origin is a counterclockwise focus. The signed angular speed
is affine in the radius. On every open radial chord from the origin
to a nonnegative crossing it is strictly positive.
-/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine

def spin (f : Coeff) (p : Plane) := wedge p (vel f p)
def initial (f : Coeff) (p : Plane) := wedge p (act (jac f 0) p)

structure Rotor (f : Coeff) : Prop where
  base : vel f 0 = 0
  rot : ∀ p ≠ 0, 0 < initial f p

theorem spin_cont (f : Coeff) : Continuous (spin f) := by unfold spin wedge vel hom; fun_prop

variable {f : Coeff} {q p : Plane} {r : ℝ} {K : Set Plane}

theorem Rotor.scale (h : Rotor f) (p : Plane) (s : ℝ) :
    spin f (s • p) = s^2*(initial f p + s*ang f p) := by
  have h₀ := congrArg Prod.fst h.base
  have h₁ := congrArg Prod.snd h.base
  simp [vel,hom] at h₀ h₁
  simp [spin,initial,wedge,vel,hom,ang,act,jac,h₀,h₁]
  ring

theorem Rotor.total (h : Rotor f) (p : Plane) : spin f p = initial f p + ang f p := by
  simpa using h.scale p 1

theorem Rotor.inner (h : Rotor f) (hp : p ≠ 0) (h₀ : 0 ≤ spin f p) (hr : r ∈ Ioo 0 1) :
    0 < spin f (r • p) := by
  rw [h.scale]
  apply mul_pos (sq_pos_of_pos hr.1)
  rw [h.total] at h₀
  nlinarith only [mul_nonneg h₀ hr.1.le,mul_pos (h.rot p hp) (sub_pos.mpr hr.2)]

theorem Rotor.spin_turn (h : Rotor f) (p : Plane) (v : ℝ) (hp : spin f p = 0) :
    fderiv ℝ (spin f) p (v • p) = -(v*initial f p) := by
  let u := fun t : ℝ => (1+t*v) • p
  have h₀ : u 0 = p := by simp [u]
  have hd : HasDerivAt u (v • p) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const v).const_add 1).smul_const p)
  have hc : Differentiable ℝ (spin f) := by unfold spin wedge vel hom; fun_prop
  have ht := (hc (u 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [h₀,show spin f ∘ u = fun t : ℝ => (1+t*v)^2*(initial f p+(1+t*v)*ang f p)
    by funext t; exact h.scale _ _] at ht
  have hs := ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add 1
  have he := ht.unique ((hs.pow 2).mul ((hs.mul_const (ang f p)).const_add (initial f p)))
  simp at he
  rw [h.total] at hp
  rw [map_smul,smul_eq_mul]
  linear_combination he+3*v*hp

def inner (K : Set Plane) : Set Plane := {p | ∀ r ∈ Icc (0:ℝ) 1, r • p ∉ K}
def rim (K : Set Plane) : Set Plane := {p ∈ K | ∀ r ∈ Ico (0:ℝ) 1, r • p ∉ K}

theorem inner_open (h : IsClosed K) : IsOpen (inner K) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro r hr
  have hc : Continuous (fun s : Plane × ℝ => s.2 • s.1) := by fun_prop
  exact (hc.continuousAt (x:=(p,r))).preimage_mem_nhds (h.isOpen_compl.mem_nhds (hp r hr))

theorem inner_ne (hp : p ∈ inner K) : p ∉ K := by simpa using hp 1 (by simp)

theorem rim_inner (hp : p ∈ rim K) (hr : r ∈ Ico (0:ℝ) 1) : r • p ∈ inner K := by
  intro s hs
  rw [smul_smul]
  exact hp.2 _ ⟨mul_nonneg hs.1 hr.1,(mul_le_of_le_one_left hr.1 hs.2).trans_lt hr.2⟩

theorem inner_lt (hp : p ∈ K) (hr : r • p ∈ inner K) : r < 1 := by
  by_contra! ht
  have h₀ := zero_lt_one.trans_le ht
  have hn := hr r⁻¹ ⟨(inv_pos.mpr h₀).le,inv_le_one_of_one_le₀ ht⟩
  rw [inv_smul_smul₀ h₀.ne'] at hn
  exact hn hp

theorem rim_le (hp : p ∈ K) (hr : r • p ∈ rim K) : r ≤ 1 := by
  by_contra! ht
  have h₀ := zero_lt_one.trans ht
  have hn := hr.2 r⁻¹ ⟨(inv_pos.mpr h₀).le,inv_lt_one_of_one_lt₀ ht⟩
  rw [inv_smul_smul₀ h₀.ne'] at hn
  exact hn hp

theorem rim_eq (hp : p ∈ rim K) (hr : r • p ∈ rim K) (hpos : 0 < r) : r = 1 :=
  le_antisymm (rim_le hp.1 hr) (le_of_not_gt fun h => hp.2 r ⟨hpos.le,h⟩ hr.1)

def localArc (f : Coeff) (K : Set Plane) (q : Plane) :=
  ∃ z, Trajectory f z ∧ 0 < (z 0).2 ∧ affine (z 0) = q ∧ ∀ t, affine (z t) ∈ K

structure Guard (f : Coeff) (K : Set Plane) : Prop extends Rotor f where
  finiteSize : IsCompact K
  outside : (0:Plane) ∉ K
  through : ∀ p ∈ K, vel f p ≠ 0 → localArc f K p
  covers : ∀ v ≠ 0, ∃ r > (0:ℝ), r • v ∈ K ∧ (0 < spin f (r • v) ∨ vel f (r • v) = 0)

namespace Guard

variable (h : Guard f K)
include h

theorem nonzero (hp : p ∈ K) : p ≠ 0 := fun he => h.outside (he ▸ hp)

theorem origin : (0:Plane) ∈ inner K := by intro r hr; simpa using h.outside

theorem point (hp : p ≠ 0) : ∃ r > (0:ℝ), r • p ∈ rim K := by
  obtain ⟨s,hs,hq,_⟩ := h.covers p hp
  have hc : Continuous (fun r : ℝ => r • p) := by fun_prop
  let S := Icc (0:ℝ) s ∩ (fun r : ℝ => r • p) ⁻¹' K
  have hm : IsCompact S := isCompact_Icc.inter_right (h.finiteSize.isClosed.preimage hc)
  obtain ⟨r,⟨hr,hr'⟩,hb⟩ := hm.exists_isLeast ⟨s,⟨hs.le,le_rfl⟩,hq⟩
  have h₀ : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; exact h.outside (by simpa using hr'))
  refine ⟨r,h₀,hr',?_⟩
  intro t ht he
  rw [smul_smul] at he
  have hlt := mul_lt_of_lt_one_left h₀ ht.2
  exact hlt.not_ge (hb ⟨⟨mul_nonneg ht.1 h₀.le,hlt.le.trans hr.2⟩,he⟩)

theorem moving (hp : p ∈ rim K) : 0 < spin f p ∨ vel f p = 0 := by
  obtain ⟨s,hs,hq,hspin⟩ := h.covers p (h.nonzero hp.1)
  have hb : 1 ≤ s := le_of_not_gt fun hb => hp.2 s ⟨hs.le,hb⟩ hq
  rcases hb.eq_or_lt with he|he
  · simpa [←he] using hspin
  have hn : 0 ≤ spin f (s • p) := by
    rcases hspin with hn|hn
    · exact hn.le
    · simp [spin,hn,wedge]
  left
  have ht := h.toRotor.inner (h.nonzero hq) hn ⟨inv_pos.mpr hs,inv_lt_one_of_one_lt₀ he⟩
  rwa [inv_smul_smul₀ hs.ne'] at ht

theorem nonneg (hp : p ∈ rim K) : 0 ≤ spin f p := by
  rcases h.moving hp with ht|ht
  · exact ht.le
  · simp [spin,ht,wedge]

theorem positive (hp : p ∈ inner K) (hn : p ≠ 0) : 0 < spin f p := by
  obtain ⟨s,hs,hq⟩ := h.point hn
  have hb : 1 < s := lt_of_not_ge fun hb => hp s ⟨hs.le,hb⟩ hq.1
  have ht := h.toRotor.inner (h.nonzero hq.1) (h.nonneg hq) ⟨inv_pos.mpr hs,inv_lt_one_of_one_lt₀ hb⟩
  rwa [inv_smul_smul₀ hs.ne'] at ht

end Guard
end Chambers.Wheel
