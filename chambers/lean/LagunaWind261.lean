import LagunaValley261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Laguna
open Fence.Crowd (Only)
variable {P:Base} {a:Sheet}
def Wind (P:Base):=∃f K g H,Guard f K ∧ Enters P.W f K ∧ RadialPull P.W K ∧
    Guard g H ∧ Enters P.W g H ∧ RadialPull P.W H ∧ H⊆inner K
theorem wind (hp:(zeros P.W).Finite) (hh:Hit.Hum P.W) (he:Lagoon.Uniform P.W ∨
    ∀p,vel P.W p=0 → p≠0 → det P.W p≤0):Wind P:=by
  have hs:Tendsto (P.F 1) (𝓝[>] (0:ℝ)) (𝓝 P.W):=by
    simpa only [P.start] using ((P.continuousF 1).tendsto 0).mono_left nhdsWithin_le_nhds
  have hv:∀ᶠ t in 𝓝[>] (0:ℝ),Only (P.F 1 t) 0:=by
    rcases he with h|h
    · exact (hs.eventually h).mono fun t h=>h (P.origin _ _)
    filter_upwards [self_mem_nhdsWithin] with t ht p hz
    by_contra hn
    have hr:=P.rising one_pos (show 0<t from ht)
    rw [P.start] at hr
    have h₁:=h p (hr.equilibria.subset hz.zero) hn
    have hd:=hz.det
    rw [Base.F,SaddleForm.det_left] at hd
    exact hd.not_ge (mul_nonpos_of_nonneg_of_nonpos (P.norm zero_le_one t).le h₁)
  have hr:Rotor P.W:=SecWeak.rotor ..
  have hh':∀ᶠ t in 𝓝[>] (0:ℝ),0<t ∧ Rotor (P.F 1 t) ∧ 0<det (P.F 1 t) 0 ∧ 0<tr (P.F 1 t) 0 ∧ Turns (P.F 1 t) P.W:=by
    filter_upwards [self_mem_nhdsWithin,hs.eventually hr.near] with t ht hr
    change 0<t at ht
    refine ⟨ht,hr (P.origin _ _),?_,?_,by simpa only [P.start] using P.rising one_pos ht⟩
    · rw [Base.F,SaddleForm.det_left];exact mul_pos (P.norm zero_le_one t) (Rich.seen P).det
    rw [P.mark];positivity
  obtain ⟨t,⟨ht,rt,hd,hs',h₁⟩,ho,hG⟩:=(hh'.and (hv.and (hs.eventually hh))).exists
  obtain ⟨K,hK⟩:=hG ⟨rt.base,hs'⟩
  have hk:=periodic_guard rt hd hK (ho.around _ hK)
  have hrk:=RegularRim.of_orbit hK
  obtain ⟨s,⟨hs,rs,hd,ht',h₂⟩,hl⟩:=(hh'.and ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds)).exists
  have hu:=P.rising one_pos hl
  obtain ⟨H,hH,hh,hH'⟩:=hk.pull_orbit rs (hu.enters hrk) (hu.pull hk hrk) ht' hd (h₂.equilibria.symm ▸ hp)
  have hg:=periodic_guard rs hd hH hH'
  have hrh:=RegularRim.of_orbit hH
  exact ⟨_,K,_,H,hk,h₁.enters hrk,h₁.pull hk hrk,hg,h₂.enters hrh,h₂.pull hg hrh,hh⟩
end Laguna
theorem Sheet.Plateau.wind {a:Sheet} (h:a.Plateau) (hf:Hit.Breath (a.F 0)):Laguna.Wind a.helm.model:=
  Laguna.wind h.finite_model ((hf.hums h).pull h.push h.frequency) (h.only hf)
end Chambers.Sct.Inlet
