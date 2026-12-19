import CornersMaps261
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

def Images (n:ℕ):Set Coeff:={g |
    (∃ (p:Params) (a:Plane),Ascend.LeastSide p ∧ Loaded n (model p) a ∧ g=clockwise (model p) a) ∨
    (∃ (p:DoubleParams) (a:Plane),p.SmallRegion ∧ Loaded n (coefficients p.field) a ∧
      g=clockwise (coefficients p.field) a)}
theorem sign_frame {M:Matrix2} {s c:ℝ} (hs:0<s) (hc:c≠0)
    (he:determinant M=c*s⁻¹-0*0):0<determinant M*c:=by
  rw [he,show (c*s⁻¹-0*0)*c=c^2*s⁻¹ by ring]
  exact mul_pos (sq_pos_of_ne_zero hc) (inv_pos.mpr hs)
theorem Strict.visit (h:Strict n p m) (hn:0<n):
    ∃ g∈Images n,JoinedIn U (reflect p.make) g:=by
  have hv:=positive_mark (congrArg Prod.snd h.count) hn
  rw [Tests.spec] at hv
  rcases ChamberCorners.all_roots hv h.upper h.mixed with ⟨⟨w⟩⟩|⟨⟨w⟩⟩
  · have hy:0<(act (Ascend.matrix w) m+0).2:=by rw [Ascend.mat];exact Tests.Roots.mot w h.upper
    have hh:=transport (Ascend.push_model w) h.toFound w.change.nz (sign_frame w.hs w.change.nz rfl) hy
    have hp:Ascend.LeastSide w.params:=
      ⟨div_pos w.hr w.hs,h.left,h.right,Ascend.least_strict w h.left h.right h.sharp⟩
    exact ⟨_,.inl ⟨_,_,hp,hh.1,rfl⟩,hh.2⟩
  have hy:0<(act (Tests.Both.matrix w) m+0).2:=by rw [Tests.Both.mat,w.ordinate];exact div_pos h.upper w.hr
  have hh:=transport (Tests.Both.push w) h.toFound w.change.nz (sign_frame w.hr w.change.nz rfl) hy
  have hp:w.params.SmallRegion:=⟨Tests.Both.regular w (.inl h.right) (by linarith [h.left]),h.left,h.right,
    pos_of_mul_pos_left (h.sharp.trans_eq w.L_score.symm) (by positivity)⟩
  exact ⟨_,.inr ⟨_,_,hp,hh.1,rfl⟩,hh.2⟩
theorem enter {x:Last.Row} (ha:x∈Last.sector n 1 3) (hn:0<n):∃ g∈Images n,JoinedIn U x.val g:=by
  obtain ⟨hz,ht⟩:=typed ha
  obtain ⟨p,m,h,hj⟩:=extract hz ht hn
  obtain ⟨q,a,k,hi⟩:=h.strict
  obtain ⟨g,hg,hh⟩:=k.visit hn
  exact ⟨g,hg,(hj.trans (Ascend.reflected_path _ hi)).trans hh⟩
end Chambers.Corners