import HingePierTune261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open Ascend (Base fit LeastSide)
variable {x y r:ℝ}
open Offset (Raw)
variable {a w:Raw}

open FourCycles
open Ascend (least_strict)
set_option maxHeartbeats 910000 in
theorem opposite_data {p:Raw} (hs:Strict p) (ht:tr p.make m<0) (hm:0<m.2)
    (hn:3≤(sizes p.make m).2):0<p.B ∧ 0<p.g:=by
  have hx:¬Pick p.make m:=fun h=>(show ¬(3:ℕ∞)≤2 by norm_num) (hn.trans h.ceiling)
  obtain ⟨hl,hq,ha,hb,hg⟩:=hs
  have hh:m∈(Tests.chart p).field.marks:=by rw [←Tests.spec];exact mark ((show (2:ℕ∞)≤3 by norm_num).trans hn)
  have hv:p.B*(1+2*p.q)*p.g≠0:=mul_ne_zero (mul_ne_zero hb (by linarith only [hl])) hg
  rcases ChamberCorners.all_roots hh hm hv with ⟨⟨w⟩⟩|⟨⟨w⟩⟩
  · have h:=Ascend.push_model w
    have hy:0<(act (Ascend.matrix w) m+0).2:=by rw [Ascend.mat];exact Tests.Roots.mot w hm
    have hp:LeastSide w.params:=⟨div_pos w.hr w.hs,hl,hq,least_strict w hl hq ha⟩
    have hs:0<w.change.scale:=by
      rcases lt_or_gt_of_ne w.change.nz with hv|hv
      swap
      · exact hv
      have he:0<tr (model w.params) (act (Ascend.matrix w) m+0):=by
        rw [(h.eigenvalues m).1,smul_tr];exact mul_pos_of_neg_of_neg hv ht
      exact (hx ⟨_,_,_,_,w.change.nz,h,hy,.inl ⟨_,rfl,hp,he⟩⟩).elim
    have hm:0<p.B:=pos_of_mul_pos_left (inv_pos.mp hs) w.hs.le
    have hw:(1+2*p.q)*p.g=p.B*w.s*w.r:=w.prod
    exact ⟨hm,pos_of_mul_pos_right (hw.symm ▸ mul_pos (mul_pos hm w.hs) w.hr) (by linarith)⟩
  have hy:0<(act (Tests.Both.matrix w) m+0).2:=by rw [Tests.Both.mat,w.ordinate];exact div_pos hm w.hr
  have hp:w.params.SmallRegion:=⟨Tests.Both.regular w (.inl hq) (by linarith only [hl]),hl,hq,
    pos_of_mul_pos_left (ha.trans_eq w.L_score.symm) (by positivity)⟩
  exact (hx ⟨_,_,_,_,w.change.nz,Tests.Both.push w,hy,.inr ⟨_,rfl,hp⟩⟩).elim
theorem Post.elevated (hp:Post a.make m z):0<m.2:=by simpa [jac,Raw.make] using hp.yard.2.2
theorem roots (hs:Strict a) (hp:Post a.make m z) (hc:Credit a.make m 3 1):
    Nonempty (Tests.chart a).Roots ∧ 0<a.B:=by
  obtain ⟨t,ht,hn⟩:=seeks hp hc
  obtain ⟨hB,hg⟩:=opposite_data (p:=tune a m t) hs ht hp.elevated hn
  change 0<a.B at hB
  change 0<a.g at hg
  have hq:0<1+2*a.q:=by linarith only [hs.1]
  have hv:=congrArg Prod.snd hp.room.zero
  have he:=hp.flat
  simp [vel,hom,Raw.make] at hv
  simp [tr,Raw.make] at he
  let r:=m.2
  let s:=(1+2*a.q)*a.g/(a.B*r)
  have hr:0<r:=hp.elevated
  have hu:0<s:=div_pos (mul_pos hq hg) (mul_pos hB hr)
  have hsum:a.d=a.B*(s-r):=by
    unfold s
    field_simp
    unfold r
    linear_combination m.2*he-(1+2*a.q)*hv
  have hprod:(1+2*a.q)*a.g=a.B*s*r:=by unfold s;field_simp
  exact ⟨⟨⟨r,s,hr,hu,hB.ne',hsum,hprod⟩⟩,hB⟩

end Pier

end Chambers.Hinge
