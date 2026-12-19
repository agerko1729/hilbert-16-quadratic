import AscendDuneChannel261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Channel
open Dune.Stream (lo hi)
open Bautin.Sky (Mismatch)
variable {t:ℝ}

theorem lower_hard (h:Good c)
    (hf:∀m:Plane,0<m.2→c.flipped.field.eval m=0→0<c.flipped.field.trace m→Hard c.flipped m):
    LowerHard c:=by
  intro G z hg he hy hs
  have ha:=h.pos
  let u:=c.flipConjugacy ha.ne'
  have hu : ContDiff ℝ 3 u.map := by change ContDiff ℝ 3 c.flipPoint;unfold Params.flipPoint;fun_prop
  have hp:0<(u.map z).2:=div_pos (neg_pos.mpr hy) ha
  have ht:0<c.flipped.field.trace (u.map z):=by
    rw [Tests.flip_trace ha]
    exact mul_pos_of_neg_of_neg (show (-c.A)⁻¹<0 by rw [inv_neg];exact neg_neg_of_pos (inv_pos.mpr ha)) (h.back he hy)
  obtain ⟨P,r,hP,hv⟩:=(hf _ hp (u.equilibrium he) ht).front hp (u.equilibrium he)
    (u.periodic hg) (Conjugacy.surrounds_map u.map hs)
  obtain ⟨s⟩ := Retention.section_exists hg
  let t := s.return_at hg
  obtain ⟨Q,hQ,hm⟩ := u.returnAt t hu
  rw [hP.deriv_eq hQ] at hv
  refine ⟨_,_,t,?_⟩
  intro h₁
  rcases hm with ⟨_,rfl⟩|⟨_,he⟩
  · exact hv h₁
  rw [h₁,one_mul] at he
  exact hv he
theorem low_mirror (h:Sun c) : lo c.flipped=hi c/c.A:=by
  have ha:=h.pos
  unfold lo hi Params.k Params.flipped;dsimp;field_simp
theorem back (h:Good c) (ht:c.θ<0) (ha:c.α≤0) (hq:c.q≤1/3) (hl:0≤hi c):LowerHard c:=by
  apply lower_hard h
  intro m _ _ he
  apply front (h.toSun.flip.large ht) _ he hq
  · rw [low_mirror h.toSun];exact div_nonneg hl h.pos.le
  rw [(c.flipped_residues h.pos).2];exact div_nonneg (neg_nonneg.mpr ha) h.pos.le

theorem weak_back (h:Good c) (ht:c.θ≤0) (ha:c.α=0):LowerHard c:=by
  rcases ht.lt_or_eq with ht|ht
  · exact fun _ _=>(h.desk ha ht).shape.choose_spec.back
  have hk:Equal.Level c:=⟨h.toSun,ha,ht,h.away⟩
  exact (Equal.top h.toSun h.away h.pure hk.down_miss).lower
end Channel

end Chambers.Ascend.Dune
