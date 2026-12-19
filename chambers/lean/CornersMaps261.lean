import CornersGeneric261
import AscendLeastSide261
import AscendReverse261
import CornersDamping261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Corners
open Chambers.Affine
variable {f:Coeff} {m z:Plane} {G:Set Plane}
open Offset (Raw)
open Ascend (alternate_raw rawOf spec_raw score_down)
variable {n:ℕ}
variable {p:Raw}

open FourCycles (Params DoubleParams)
open Bautin (model)
open Perturb (coefficients)

def clockwise (f:Coeff) (m:Plane):Coeff:=if 0<tr f m then reflect f else -f
structure Loaded (n:ℕ) (f:Coeff) (m:Plane):Prop where
  live:f∈U
  zero:vel f m=0
  pos:0<m.2
  trace:tr f m≠0
  full:sizes f m=((n:ℕ∞),(n:ℕ∞))

theorem transport {M:Matrix2} {c:ℝ} (hh:Pushes M 0 (c • p.make) f) (h:Found n p m)
    (hc:c≠0) (hd:0<determinant M*c) (hz:0<(act M m+0).2):
    Loaded n f (act M m+0) ∧ JoinedIn U (reflect p.make) (clockwise f (act M m+0)):=by
  have ht:tr f (act M m+0)=c*tr p.make m:=by
    rw [(hh.eigenvalues m).1]
    simp [tr];ring
  have he:vel f (act M m+0)=0:=by
    rw [hh.forward,vel,smul_hom,show hom p.make m 1=0 from h.zero,smul_zero,act_zero]
  have hv:Loaded n f (act M m+0):=
    ⟨hh.regular.mpr ((scale_U hc _).mpr h.reg),he,hz,ht.symm ▸ mul_ne_zero hc h.source.ne',
     ((sizes_scale hc p.make m).trans (hh.sizes_eq m)).symm.trans h.count⟩
  refine ⟨hv,?_⟩
  rcases mul_pos_iff.mp hd with ⟨hm,hc⟩|⟨hm,hc⟩
  · rw [clockwise,ht,ite_eq_left (mul_pos hc h.source)]
    have hj:=joined_scale h.reg hc
    exact Ascend.reflected_path _ (hj.trans (hh.joined hm hj.target_mem))
  rw [clockwise,ht,ite_eq_right (mul_neg_of_neg_of_pos hc h.source).not_gt]
  have hp : Pushes M 0 ((-c) • p.make) (-f) := by
    simpa only [neg_smul,one_smul] using Ascend.scale_push hh (-1)
  have hx := Ascend.scale_push (mirror_push (reflect p.make)) (-c)
  rw [reflect_twice] at hx
  have hs := joined_scale ((reflect_U p.make).mpr h.reg) (neg_pos.mpr hc)
  exact hs.trans ((hx.comp hp).joined (by
    rw [det_comp]
    exact mul_pos_of_neg_of_neg hm (by norm_num [mirror2,Affine.determinant,wedge])) hs.target_mem)

theorem positive_mark (hf:(sizes f m).2=n) (hn:0<n):m∈(field f).marks:=by
  change ((field f).nest m).Nonempty
  by_contra! he
  change ((field f).nest m).encard=n at hf
  rw [he,encard_empty] at hf
  have hv:0<(n:ℕ∞):=by exact_mod_cast hn
  exact hv.ne hf
end Chambers.Corners