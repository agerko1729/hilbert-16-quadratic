import ZephyrDikeGrid261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Dike
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (horiz)
open Stream.Rill (total read body wind)
open Slope (Peak dry cost₀ price)
variable {p d:Params} {m:Plane} {x y s t ℓ:ℝ}

open FourCycles FourCycles.Confinement FourCycles.One.Stable
theorem returns (h:Cross d m x) (hd:deriv (Duets.D d m) x≤0):∃G:Orbit,∃P:ℝ→ℝ,
    ReturnAt d.field G P x∧G⊆upperHalfPlane∧deriv P x≤1:=by
  obtain ⟨G,hG,hP⟩:=h.ray.orbit h.zero h.fix
  have hv:launch m x∈G∩markRay m:=hG.symm ▸ mem_singleton _
  have hz:=periodic_inside hP.periodic (enclosed_good h.surrounds h.zero) (horiz d) hv.1
  change deriv (FourCycles.Confinement.delta d.field m) x≤0 at hd
  rw [FourCycles.Confinement.delta_eq h.ray h.zero,sub_nonpos] at hd
  exact ⟨G,_,hP,FourCycles.Confinement.upper_orbit hP.periodic hz h.zero h.pos,hd⟩
theorem angle (hq:d.q=p.q) (hc:d.C=p.C):d.θ=p.θ:=by unfold Params.θ Params.k;rw [hq,hc]
theorem unit (d:Params):ChamberCoercive.U d.q (ChamberCoercive.X d.q d.A)=(dry d)^(1/d.k):=by rw [one_div];rfl
theorem ratio (d:Params):ChamberCoercive.R d.q d.A d.α d.β d.θ=cost₀ d/(dry d)^(1/d.k):=by rw [ChamberCoercive.R,unit];rfl

namespace Grid
variable (b:Grid p)
def ceiling:=max b.T (b.T*(ChamberCoercive.C p.q*b.B/p.θ)^(b.τ⁻¹))
theorem bound (w:Slope.Peak d) (hq:d.q=p.q) (hc:d.C=p.C) (hx:Cross d m x)
    (hd:deriv (Duets.D d m) x≤0) (hv:b.Valid d):d.A≤b.ceiling:=by
  rcases le_total d.A b.T with h|h
  · exact h.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have hh:ChamberCoercive.Large d.q d.A:=by rw [hq];exact (b.large _ h).1
  obtain ⟨G,P,hP,hu,hr⟩:=returns hx hd
  have ht: (d.A/b.T)^b.τ*ChamberCoercive.R d.q d.A d.α d.β d.θ ≤ b.B:=by
    rw [ratio, Real.div_rpow w.pos.le b.Tpos.le,div_mul_div_comm,div_le_iff₀
      (mul_pos (Real.rpow_pos_of_pos b.Tpos _) (Real.rpow_pos_of_pos w.tall _))]
    linarith only [hv.2]
  have he:=ChamberCoercive.compact_bound hh w.angle w.inner w.outer hP hu hr b.Tpos b.tpos ht
  rwa [angle hq hc,hq] at he
theorem free (w:Slope.Peak d) (hq:d.q=p.q) (hc:d.C=p.C) (hx:Cross d m x)
    (hd:deriv (Duets.D d m) x≤0) (ha:b.T≤d.A) (hy:y∈Ico (-1:ℝ) 0):0<d.R y:=by
  rcases hy.1.eq_or_lt with rfl|hl
  · exact (div_pos_iff_of_pos_right (add_pos zero_lt_one w.pos)).mp w.outer
  by_contra! he
  obtain ⟨G,P,hP,hu,hr⟩:=returns hx hd
  have hh:=ChamberSplitBound.physical w.left (hq.symm ▸ b.small) w.pos w.inner w.outer w.angle le_rfl
    (neg_pos.mpr hy.2) (show -y<1 by linarith only [hl]) (by simpa using he) hu hP hr
  rw [angle hq hc,hq] at hh
  exact (hh.trans b.split).not_ge ha
end Grid
end Chambers.Ascend.Dune.Zephyr.Dike