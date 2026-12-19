import SpringAdverse261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
variable (h:Dock f p M N m) (hr:Ray p r)
def lineTest (p:Raw) (r:ℝ):=alpha p*(1-p.q)*r-(1+p.q)*p.B
theorem shape (h:Family p M N):0<alpha p ∧ 0<(Tests.chart p).score:=by
  rcases h with ⟨a,h,rfl,rfl,rfl⟩|⟨a,h,hk,rfl⟩
  · have hb:0<1+2*a.q:=by linarith only [h.left]
    have hg:0<1-a.q:=by linarith only [h.right]
    have ha: (Tests.chart (Rock.neg a)).score=a.θ*((1-a.q)*(1+2*a.q)^2):=by
      unfold Params.θ Params.k
      change (1-a.q)*(1+2*a.q)^2*a.C+a.q*(1+a.q)*1^2=_
      have ht:1+a.q*2≠0:=by linarith only [hb]
      field_simp
    exact ⟨hb,ha.symm ▸ mul_pos h.theta (mul_pos hg (sq_pos_of_pos hb))⟩
  have hb:0<1+2*a.q:=by linarith only [h.hq]
  have ha: (Tests.chart (Rock.pos a)).score=a.L*(1+2*a.q)^2:=by
    unfold DoubleParams.L
    change (1-a.q)*(1+2*a.q)^2*a.C+a.q*(1+a.q)*(-1)^2=_
    have ht:1+a.q*2≠0:=by linarith only [hb]
    field_simp
  exact ⟨hb,ha.symm ▸ mul_pos h.hL (sq_pos_of_pos hb)⟩
include hr in
theorem wide (ha:Family p M N):0<lineTest p r:=by
  have hl:=ha.leading.1
  obtain ⟨ht,hh⟩:=shape ha
  have hb:=mul_pos (mul_pos ht (show 0<1-p.q by linarith)) hr.1
  rcases le_total p.B 0 with hn|hn
  · have hk:0<1+p.q:=by unfold alpha at ht;linarith
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hk.le hn).trans_lt hb)
  have he:lineTest p r*(alpha p*(1-p.q)*r-p.q*p.B)=(Tests.chart p).score:=by
    unfold lineTest alpha Perko.Chart.score Tests.chart;dsimp only
    linear_combination ((1+2*p.q)^2*(1-p.q))*hr.2.1
  exact pos_of_mul_pos_left (he.symm ▸ hh)
    (sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hl.le hn).trans_lt hb)).le
include h hr in
theorem heated:0<spin p m*bend p r m:=by
  have ha:=split hr h.zero
  have hb:=rate h hr
  rw [show fee p r= -(side p r m*bend p r m) from eq_neg_of_add_eq_zero_right ha] at hb
  exact pos_of_mul_pos_right (show 0<side p r m*(spin p m*bend p r m) by linarith only [hb]) (depth h hr).le
include h hr in
theorem weight_neg:tall p m r<0:=by
  have hq:=h.family.leading.1
  have hd:=h.pos
  have ht:0<alpha p:=(shape h.family).1
  unfold tall
  rcases mul_pos_iff.mp (heated h hr) with ha|ha
  · rcases le_or_gt (lip r m) 0 with hb|hb
    · exact sub_neg_of_lt ((mul_nonpos_of_nonneg_of_nonpos ha.1.le hb).trans_lt (mul_pos ht hd))
    have he:p.q*tall p m r=m.2*alpha p*bend p r m+m.2*lineTest p r*lip r m:=by
      rw [orient h.flat]
      have hv:=length hr h.flat
      unfold tall lineTest spin alpha beta lip at *
      linear_combination p.q*(1+2*p.q)*hv
    exact neg_of_mul_pos_right (he.symm ▸ add_pos (mul_pos (mul_pos h.up ht) ha.2)
      (mul_pos (mul_pos h.up (wide hr h.family)) hb)) hq.le
  have hu:0<lip r m:=by
    apply pos_of_mul_pos_right _ hr.2.2.le
    rw [orient h.flat] at ha
    linarith only [ha.2,mul_neg_of_neg_of_pos hq (depth h hr)]
  exact sub_neg_of_lt ((mul_neg_of_neg_of_pos ha.1 hu).trans (mul_pos ht hd))
end Slope
end Chambers.Rock.Spring