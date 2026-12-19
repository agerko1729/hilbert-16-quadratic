import ZephyrSlopeEnd261
import StrandRefCoercive261
import StrandRefSplitBound261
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

structure Grid (p:Params) where
  orig:Slope.Peak p
  small:p.q<1/3
  B:ℝ
  τ:ℝ
  T:ℝ
  bpos:0<B
  tpos:0<τ
  split:ChamberSplitBound.cutoff p.q p.θ<T
  radius:p.k/p.q<T
  first:p.A<T
  large:∀A≥T,ChamberCoercive.Large p.q A∧ChamberCoercive.Higher p.q A p.θ B
  slow:τ≤ChamberCoercive.time p.q p.θ B
namespace Grid
variable (b:Grid p)
def Valid (d:Params):=cost₀ d≤b.B*(dry d)^(1/d.k) ∧ d.A^b.τ*cost₀ d≤b.B*b.T^b.τ*(dry d)^(1/d.k)
def Strict (d:Params):=cost₀ d<b.B*(dry d)^(1/d.k) ∧ d.A^b.τ*cost₀ d<b.B*b.T^b.τ*(dry d)^(1/d.k)
theorem Strict.valid {b:Grid p} (h:b.Strict d):b.Valid d:=⟨h.1.le,h.2.le⟩
theorem Tpos:0<b.T:=b.orig.pos.trans b.first
theorem early (h:Slope.Peak d) (ha:d.A<b.T) (hr:cost₀ d≤b.B*(dry d)^(1/d.k)):
    d.A^b.τ*cost₀ d<b.B*b.T^b.τ*(dry d)^(1/d.k):=by
  have hj:=mul_le_mul_of_nonneg_left hr (Real.rpow_pos_of_pos h.pos b.τ).le
  have he:=mul_lt_mul_of_pos_right (Real.rpow_lt_rpow h.pos.le ha b.tpos) (mul_pos b.bpos (Real.rpow_pos_of_pos h.tall (1/d.k)))
  linarith only [hj,he]
end Grid
theorem prepare (w:Slope.Peak p) (hs:p.q<1/3):∃b:Grid p,b.Strict p:=by
  obtain ⟨B,hB⟩:=exists_gt (max 0 (cost₀ p/(dry p)^(1/p.k)))
  obtain ⟨hB,hu⟩:=max_lt_iff.mp hB
  obtain ⟨A,hA⟩:=ChamberCoercive.eventually_large w.left hs hB p.θ
  obtain ⟨T,hT⟩:=exists_gt (max (max A p.A) (max (ChamberSplitBound.cutoff p.q p.θ) (p.k/p.q)))
  simp only [max_lt_iff] at hT
  have hc:0<ChamberCoercive.C p.q:=by
    have hq:=w.left
    have hk:0<ChamberCoercive.k p.q:=w.k_pos
    unfold ChamberCoercive.C ChamberCoercive.c ChamberCoercive.m ChamberCoercive.U;positivity
  let τ:=ChamberCoercive.time p.q p.θ B
  have hτ:0<τ:=div_pos (mul_pos w.left w.angle) (mul_pos (mul_pos (mul_pos two_pos w.k_pos) hc) hB)
  let b:Grid p:=⟨w,hs,B,τ,T,hB,hτ,hT.2.1,hT.2.2,hT.1.2,fun A h=>hA _ (hT.1.1.le.trans h),le_rfl⟩
  have hr:cost₀ p<b.B*(dry p)^(1/p.k):=(div_lt_iff₀ (Real.rpow_pos_of_pos w.tall _)).mp hu
  exact ⟨b,hr,b.early w b.first hr.le⟩
end Chambers.Ascend.Dune.Zephyr.Dike