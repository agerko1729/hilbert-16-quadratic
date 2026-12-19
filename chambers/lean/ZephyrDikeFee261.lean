import ZephyrDikePrice261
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
open ChamberCoercive (step drive num loss eta)
open Motion (col)
namespace Grid
variable (b:Grid p) {u:Base}

def capFn (p:Params) (u:Base):=ChamberCoercive.U p.q (ChamberCoercive.X p.q u.1)
def fee (ℓ:ℝ) (u:Base):=u.1^ℓ*num p.q u.1 u.2.1 p.θ-b.B*b.T^ℓ*capFn p u
theorem cap_eq (hq:d.q=p.q):capFn p (read d)=(dry d)^(1/d.k):=by
  unfold capFn;rw [←hq];exact unit d
theorem fee_eq (hq:d.q=p.q) (hc:d.C=p.C) (ℓ:ℝ):
    b.fee ℓ (read d)=d.A^ℓ*cost₀ d-b.B*b.T^ℓ*(dry d)^(1/d.k):=by
  unfold fee;rw [cap_eq hq,←angle hq hc,←hq];rfl
theorem valid_eq (hq:d.q=p.q) (hc:d.C=p.C):
    b.Valid d ↔ b.fee 0 (read d)≤0∧b.fee b.τ (read d)≤0:=by
  simp [fee_eq b hq hc,Valid]
theorem strict_eq (hq:d.q=p.q) (hc:d.C=p.C):
    b.Strict d ↔ b.fee 0 (read d)<0∧b.fee b.τ (read d)<0:=by
  simp [fee_eq b hq hc,Strict]
theorem cap_reg (w:Slope.Peak d) (hq:d.q=p.q):ContDiffAt ℝ 1 (capFn p) (read d):=by
  unfold capFn ChamberCoercive.U
  have hh:ContDiff ℝ 1 (fun u:Base=>ChamberCoercive.X p.q u.1):=by unfold ChamberCoercive.X;fun_prop
  apply hh.contDiffAt.rpow_const_of_ne
  rw [←hq];exact w.tall.ne'
theorem reg (w:Slope.Peak d) (hq:d.q=p.q) (ℓ:ℝ):ContDiffAt ℝ 1 (b.fee ℓ) (read d):=by
  have hh:ContDiff ℝ 1 (fun u:Base=>num p.q u.1 u.2.1 p.θ):=by unfold num;fun_prop
  have hi:ContDiffAt ℝ 1 (fun u:Base=>u.1^ℓ) (read d):=contDiffAt_fst.rpow_const_of_ne w.pos.ne'
  exact (hi.mul hh.contDiffAt).sub (contDiffAt_const.mul (cap_reg w hq))
theorem motion (d:Params) (k:Base):HasDerivAt (Stream.Rill.line d k) k 0:=by
  unfold Stream.Rill.line
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const k).const_add (read d)
theorem along (w:Slope.Peak d) (hq:d.q=p.q) (ℓ:ℝ) (k:Base):
    HasDerivAt (fun x=>b.fee ℓ (Stream.Rill.line d k x)) (col (b.fee ℓ) k (read d)) 0:=
  ((b.reg w hq ℓ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq _ (motion d k) (by simp [Stream.Rill.line])
end Grid
end Chambers.Ascend.Dune.Zephyr.Dike