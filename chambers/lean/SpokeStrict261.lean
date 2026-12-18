import SpokeImage261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Spoke
open Chambers.Affine Wheel
variable {g f : Coeff} {K : Set Plane} {t x : ℝ}

theorem wind (h : Guard g K) (hr : RegularRim g K) (r : Rail g)
    (he : Rail.Shift g f t) (ht : t≠0) : Wind t f K := by
  intro p hp hn a ha
  have hb := hr.strict h hp hn
  have hy : p.2≠0 := by
    intro hv
    rw [he p,hv,mul_zero,show ((0,0):Plane)=0 from rfl,add_zero] at ha
    rw [spin,ha,wedge_scale₂,wedge_fixed,mul_zero] at hb
    exact lt_irrefl _ hb
  have hl := r.moving_pos h (fun q hq hz => (hr q hq hz).elim) hp (spin_move hb)
  have hh := r.forward (p:=p) he
  rw [ha,wedge_scale₁] at hh
  have hi : (t*a)*spin g p=t^2*r.c*p.2^2*r.L p := by
    unfold spin;linear_combination t*hh
  have hv := r.scale
  exact pos_of_mul_pos_left (by rw [hi];positivity) hb.le

def In (f : Coeff) (x : ℝ) := ∃g K,Guard g K ∧ peg x∈rim K ∧ Enters f g K ∧ RadialPull f K
def Out (f : Coeff) (x : ℝ) := ∃g K,Guard g K ∧ peg x∈rim K ∧ Beyond f g K ∧ RadialPush f K

theorem strict (hf : Rotor f) (h : Guard g K) (hg : (field g).PeriodicOrbit K)
    (ha : FourCycles.Surrounds K 0) (hd : 0<det g 0) (hx : peg x∈rim K) (r : Rail g)
    (he : Rail.Shift g f t) (ht : t≠0) : (0<t → Out f x) ∧ (t<0 → In f x) := by
  have hr := RegularRim.of_orbit hg
  let a := fun s => -t*s
  have h₀ : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (show Continuous a by unfold a;fun_prop).tendsto 0
    rw [show a 0=0 from mul_zero _] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hs := ((continuous_swing f).tendsto (-0)).comp h₀.neg
  rw [neg_zero,swing_zero] at hs
  obtain ⟨s,h₁,h₂,h₃⟩ := ((raise r he h hr).and ((h₀.eventually (holder h hg ha hd)).and
    (hs.eventually ((wind h hr r he ht).near h hf ht)))).exists
  let u := a s
  have hW : Wind t f (edge u K) := Wind.image (h₃ (fixed _ hf.base))
  have hy : peg x∈rim (edge u K) := h₂.orbit_rim (periodic hg u) ⟨peg x,hx.1,slip_peg _ _⟩
  have hp : ∀q∈rim (edge u K), 0<t*wedge (vel f q) (vel (swung u g) q) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := hq.1
    rw [show u= -t*s from rfl,rule r he,←mul_assoc]
    exact mul_pos (mul_self_pos.mpr ht) (h₁ p (h.orbit_rim hg hp))
  constructor
  · intro ht
    exact ⟨_,_,h₂,hy,fun p he => pos_of_mul_pos_right (hp p he) ht.le,
      fun p he hn a ha => pos_of_mul_pos_right (hW p he hn a ha) ht.le⟩
  intro ht
  refine ⟨_,_,h₂,hy,?_,fun p he hn a ha => neg_of_mul_pos_right (hW p he hn a ha) ht.le⟩
  intro p he
  have hh := neg_of_mul_pos_right (hp p he) ht.le
  unfold wedge at hh ⊢
  linarith only [hh]
end Chambers.Spoke