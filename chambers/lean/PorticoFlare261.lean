import PorticoFilmEnd261
import HingePierEnd261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Rock.Marina (Claim Sharp)
open Offset (Raw)
open Ascend (LeastSide)
open Ascend.Basin (Mark Area)
variable {u:Raw} {m:Plane}
def Flare (u:Raw):Prop:=∃w:(Tests.chart u).Roots,0<w.change.scale ∧ Area w.params
lemma judge_sink (h:Claim u.make m) (hy:0<m.2) (ht:tr u.make m<0) (he:Sharp u.q u.B u.C):Flare u:=by
  by_cases hg:u.g=0
  · exact (h.fail (h.station he) (Tests.line_clean hg he.2.1.ne (by linarith [he.2.1]) he.2.2.2 he.pos.ne'
      (h.station he).zero ht.ne)).elim
  have hh:u.N≠0:=mul_ne_zero (mul_ne_zero he.2.2.2 (by linarith [he.1])) hg
  rcases ChamberCorners.all_roots (h.marked he) hy hh with ⟨⟨w⟩⟩|⟨⟨w⟩⟩
  · have ha:0<(act (Ascend.matrix w) m+0).2:=by rw [Ascend.mat];exact Tests.Roots.mot w hy
    have hp:LeastSide w.params:=⟨div_pos w.hr w.hs,he.1,he.2.1,Ascend.least_strict w he.1 he.2.1 he.2.2.1⟩
    have k:=h.move w.change.nz (Ascend.push_model w)
    have hi:=((Ascend.push_model w).eigenvalues m).1
    rw [smul_tr] at hi
    rcases lt_or_gt_of_ne w.change.nz with hn|hn
    · have hs:0<tr (Bautin.model w.params) (act (Ascend.matrix w) m+0):=hi.symm ▸ mul_pos_of_neg_of_neg hn ht
      exact (h.fail (h.station he) (Tests.Clean.unscale w.change.nz (Tests.Clean.unpush (Ascend.push_model w)
        (Rock.Marina.cautionn hp ha hs k.1 k.2.2.2)))).elim
    have hk:Corners.Room (Bautin.model w.params) (act (Ascend.matrix w) m+0):=
      ⟨Corners.ChamberTag hp.right (div_pos he.pos (sq_pos_of_ne_zero he.2.2.2)) rfl rfl rfl,
        (field_eval ..).symm.trans k.1.1,(FourCycles.good_det k.1).trans_eq (field_det ..)⟩
    obtain ⟨x,hx⟩:=Quay.find hk ha k.2.2.1
    exact ⟨w,hn,Ascend.Basin.negative (hx.least hp ((Ascend.trace ..).trans_lt (hi.trans_lt (mul_neg_of_pos_of_neg hn ht))))⟩
  have ha:0<(act (Tests.Both.matrix w) m+0).2:=by rw [Tests.Both.mat,w.ordinate];exact div_pos hy w.hr
  have hp:w.params.SmallRegion:=⟨Tests.Both.regular w (.inl he.2.1) (by linarith only [he.1]),he.1,he.2.1,
    pos_of_mul_pos_left (he.2.2.1.trans_eq w.L_score.symm) (by positivity)⟩
  have k:=h.move w.change.nz (Tests.Both.push w)
  exact (h.fail (h.station he) (Tests.Clean.unscale w.change.nz (Tests.Clean.unpush (Tests.Both.push w)
    (Rock.Marina.cautionp hp ha k.2.1 k.1 k.2.2.2)))).elim

def Coal (g:Coeff):=∃u:Raw,u.make=g ∧ Flare u
lemma Flare.physical (h:Flare u):0<u.B ∧ 0<u.g ∧ u.d<0:=by
  obtain ⟨w,hs,k⟩:=h
  have hb:0<u.B:=pos_of_mul_pos_left (inv_pos.mp hs) w.hs.le
  have hg:(1+2*u.q)*u.g=u.B*w.s*w.r:=w.prod
  have hd:u.d=u.B*(w.s-w.r):=w.sum
  have ha:2<w.r/w.s:=k.large
  rw [lt_div_iff₀ w.hs] at ha
  exact ⟨hb,pos_of_mul_pos_right (hg.symm ▸ mul_pos (mul_pos hb w.hs) w.hr) k.bank.le,
    hd.trans_lt (mul_neg_of_pos_of_neg hb (by linarith only [ha,w.hs]))⟩
lemma Coal.limit (hc:u.make∈closure {g|Coal g}):0≤u.B ∧ 0≤u.g ∧ u.d≤0:=by
  have hz:IsClosed {g:Coeff|0≤g 4 ∧ 0≤g 6 ∧ g 1≤0}:=(isClosed_le continuous_const (continuous_apply 4)).inter
    ((isClosed_le continuous_const (continuous_apply 6)).inter (isClosed_le (continuous_apply 1) continuous_const))
  apply closure_minimal _ hz hc
  rintro _ ⟨u,rfl,h⟩
  exact ⟨h.physical.1.le,h.physical.2.1.le,h.physical.2.2.le⟩
lemma Coal.roots (hc:u.make∈closure {g|Coal g}) (hq:-(1/2)<u.q) (hm:0<m.2) (hz:vel u.make m=0)
    (ht:tr u.make m=0) (hn:u.g≠0):∃w:(Tests.chart u).Roots,0<w.change.scale:=by
  obtain ⟨hb,hg,hd⟩:=Coal.limit hc
  have hp:0<(1+2*u.q)*u.g:=mul_pos (by linarith only [hq]) (lt_of_le_of_ne hg hn.symm)
  have hv:=congrArg Prod.snd hz
  simp [vel,hom,Raw.make] at hv
  simp [tr,Raw.make] at ht
  have he:(1+2*u.q)*u.g=(u.d+u.B*m.2)*m.2:=by linear_combination (1+2*u.q)*hv-m.2*ht
  have hb:0<u.B:=pos_of_mul_pos_left (by linarith only [pos_of_mul_pos_left (he ▸ hp) hm.le,hd]) hm.le
  obtain ⟨w⟩:=Tests.roots (show 0<u.N by rw [Raw.N,mul_assoc];exact mul_pos hb hp)
  exact ⟨w,inv_pos.mpr (mul_pos hb w.hs)⟩
end Chambers.Portico
