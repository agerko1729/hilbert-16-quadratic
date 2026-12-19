import HingeBasis261
import DuplexFrames261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Ascend (alternate_raw rawOf spec_raw score_down)
def Map (f g:Coeff):=∃M u,Pushes M u f g ∧ 0<determinant M
theorem Map.thenDo {k:Coeff} (h:Map f g) (h':Map g k):Map f k:=by
  obtain ⟨_,_,hm,hd⟩:=h
  obtain ⟨_,_,hn,he⟩:=h'
  exact ⟨_,_,hm.comp hn,by rw [det_comp];exact mul_pos he hd⟩
theorem Map.low (h:Map f g) (ha:leadingTag f= -2):leadingTag g= -2:=by
  obtain ⟨_,_,hm,hd⟩:=h
  exact (Node.Elliptic.direct_tags hm (SaddleForm.infinity_good ha) hd).1.symm.trans ha
open Chart in
theorem rect (ha:leadingTag f= -2):∃g,Map f g ∧ Rect g:=by
  obtain ⟨M,hm,he⟩:=Frames.normalize (SaddleForm.infinity_good ha)
  let a:=change M 0 f
  have hM:Map f a:=⟨M,0,change_spec M 0 f hm.ne',hm⟩
  have hz:a 9=0:=he.1
  have hc:a 10≠0:=by
    intro hn
    have hv:=Binary.negdef_iff.mp (hM.low ha) 1 0 (.inl one_ne_zero)
    simp [Binary.halfJac,hz,hn] at hv
  have hd:=shear_direct hc
  have hp:Pushes (shear a) (offset a) a (process a):=change_spec _ _ _ hd.ne'
  exact ⟨process a,hM.thenDo ⟨_,_,hp,hd⟩,processed hc hz⟩
def Order (p:Raw):= -(1/2)≤p.q ∧ p.q<0 ∧ 0≤(Tests.chart p).score
theorem least (ha:leadingTag f= -2):∃p:Raw,Map f p.make ∧ Order p:=by
  obtain ⟨g,hf,hr⟩:=rect ha
  have hk:=hf.low ha
  let c := Tests.chart (Binest.raw g)
  have he : (rawOf c).make=g := Binest.make_raw hr
  have hd := (negative_definite _).mp hk
  rw [←he,spec_raw] at hd
  obtain ⟨hq,hC⟩ := c.negative_coefficients hd
  obtain ⟨i⟩ := c.indexData hq hC
  obtain ⟨j,hi⟩ : ∃ j : c.IndexData, j.t ≤ 1/2 := by
    rcases le_or_gt i.t (1/2) with hl|hr
    · exact ⟨i,hl⟩
    exact ⟨i.exchange,show 1-i.t≤1/2 by linarith⟩
  rcases le_or_gt j.t (-c.q) with hl|hr
  swap
  · refine ⟨rawOf c,by rwa [he],show -(1/2)≤c.q by linarith,hq,?_⟩
    change 0≤c.score
    rw [j.score]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  obtain ⟨p,N,v,hN,hl,hq,ht⟩:=alternate_raw j hq hl hi
  rw [he] at hN
  rcases lt_or_gt_of_ne hN.nonsingular with hn|hn
  · have hp:=hN.comp (Tests.map_down p)
    have hs:0<determinant (compose Tests.my N):=by
      rw [det_comp]
      exact mul_pos_of_neg_of_neg (by norm_num [Tests.my,determinant,wedge]) hn
    exact ⟨Tests.down p,hf.thenDo ⟨_,_,hp,hs⟩,hl,hq,ht.trans_eq (score_down p).symm⟩
  exact ⟨p,hf.thenDo ⟨_,_,hN,hn⟩,hl,hq,ht⟩
theorem positive (ha:leadingTag p.make= -2):0<p.C:=by
  have hd:=(negative_definite _).mp ha
  rw [Tests.spec] at hd
  exact ((Tests.chart p).negative_coefficients hd).2

end Chambers.Hinge
