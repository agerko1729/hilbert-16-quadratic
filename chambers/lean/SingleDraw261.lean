import SingleMeet261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p q : Plane} {t : ℝ}
    (r : Rail g) (h : Guard g K)
    (hs : ∀ p ∈ rim K, vel g p = 0 → det g p < 0)
include r h hs

theorem draws
    (hy : ∀ p : Plane, vel g p = 0 → p.2 = 0 → 0 ≤ det g p)
    (hk : ∀ p ∈ closure (inner K), ∃ t u : ℝ, 0<t ∧ 0≤u ∧ vel g p=vel f p+u • p+(0,t*p.2))
    (hz : vel f 0=0) (hd : 0<det f 0) (ht : 0<tr f 0) (ht' : 0<tr g 0)
    (hfin : (zeros g).Finite) (hf : (zeros f).Finite) : Tests.At f 0 := by
  have hw (p : Plane) (hp : p ∈ closure (inner K)) :
      0≤wedge (vel g p) (vel f p) ∧ (vel f p=0 → p=0) := by
    obtain ⟨t,u,ht,hu,he⟩ := hk p hp
    have hl : 0 ≤ r.L p := by
      rcases h.closure_cases hp with hp|hp
      · exact (r.positive h hs hp).le
      exact r.nonneg h hs hp
    have hd : vel f p = vel g p - u • p - (0,t*p.2) := by rw [he];abel
    have hv : wedge (vel g p) (vel f p) = u*spin g p+t*r.c*p.2^2*r.L p := by
      rw [hd];simp [spin,wedge,r.field,L,S];ring
    have h₁ := mul_nonneg hu (h.closed_spin hp)
    have h₂ := mul_nonneg (mul_nonneg (mul_nonneg ht.le r.scale.le) (sq_nonneg p.2)) hl
    refine ⟨hv.symm ▸ add_nonneg h₁ h₂,fun hz => ?_⟩
    by_contra hne
    rw [hz,zero_add] at he
    have hm : vel g p≠0 := by
      intro hh
      rcases h.closure_cases hp with hp|hp
      · exact spin_move (h.positive hp hne) hh
      have hy' : (u+t)*p.2=0 := by
        have hr := congrArg Prod.snd (he.symm.trans hh)
        simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,Prod.snd_zero] at hr
        linarith only [hr]
      exact (hs _ hp hh).not_ge (hy _ hh ((mul_eq_zero.mp hy').resolve_left (add_pos_of_nonneg_of_pos hu ht).ne'))
    have hh : 0<spin g p := by
      rcases h.closure_cases hp with hp|hp
      · exact h.positive hp hne
      exact (h.moving hp).resolve_right hm
    rw [hz,show wedge (vel g p) 0=0 by simp [wedge]] at hv
    have hr : u=0 := (mul_eq_zero.mp (show u*spin g p=0 by linarith only [hv,h₁,h₂])).resolve_right hh.ne'
    rw [hr,zero_smul,zero_add] at he
    have hx : p.2≠0 := by intro h;apply hm;simp [he,h]
    have hL : r.L p=0 := (mul_eq_zero.mp (show t*r.c*p.2^2*r.L p=0 by linarith only [hv,h₁,h₂])).resolve_left
      (mul_pos (mul_pos ht r.scale) (sq_pos_of_ne_zero hx)).ne'
    rcases h.closure_cases hp with hp|hp
    · exact (r.positive h hs hp).ne' hL
    exact hm (r.contact h hs hp hL)
  have ha : PartialTurn f g K := fun p hp => (hw p hp).1
  have hh := fun p hp => (hw p hp).2
  have hr := inward_rotor h.toRotor ht' hz hd ht
    (Filter.Eventually.mono ((inner_open h.finiteSize.isClosed).mem_nhds h.origin) (fun _ hp => ha _ (subset_closure hp)))
  obtain ⟨z,hz',hw,_⟩ := h.winds_within hr ⟨hz,hd,ht⟩ ha hfin
  obtain ⟨G,hG,hp⟩ := hz'.loop hf (fun _ hp hv => hz'.outside (hh _ (hw hp) hv ▸ hp))
  exact ⟨hz,hd,.inr ⟨G,hG,h.center (hp.trans hw) hG (fun _ hp => hh _ (subset_closure hp))⟩⟩
end Chambers.Wheel.Rail

