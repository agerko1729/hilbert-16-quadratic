import CornersOnly261
import AscendLeast261
import LastAdd261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Corners
open Chambers.Affine
variable {f:Coeff} {m z:Plane} {G:Set Plane}
open Offset (Raw)
open Ascend (alternate_raw rawOf spec_raw score_down)
variable {n:ℕ}

def Lane (n:ℕ):Set (Coeff×Plane):={w | (vel w.1 w.2=0 ∧ 0<tr w.1 w.2) ∧ w.1∈U ∧ CW w.1 w.2 ∧
  sizes w.1 w.2=((n:ℕ∞),(n:ℕ∞))}
theorem lane_push {M:Matrix2} {v:Plane} {g:Coeff} (h:Pushes M v f g) (hd:0<determinant M)
    (hp:(f,m)∈Lane n):(g,act M m+v)∈Lane n:=by
  obtain ⟨⟨hz,ht⟩,hu,hc,hm⟩:=hp
  exact ⟨⟨(h.forward m).trans (by rw [hz,act_zero]),(h.eigenvalues m).1.symm ▸ ht⟩,
    (h.joined hd hu).target_mem,h.rotation hd hc,(h.sizes_eq m).symm.trans hm⟩
theorem typed {x:Last.Row} (hx:x∈Last.sector n 1 3):
    (x.val,0)∈Lane n ∧ leadingTag x.val= -2:=by
  have he:=Last.one hx
  have hs:(Zeros.sources x.val).ncard=1:=congrArg (fun z=>z.2.2.1) he
  have hn:(Zeros.sinks x.val).ncard=0:=congrArg (fun z=>z.2.2.2) he
  have hk:(Zeros.saddles x.val).ncard=3:=congrArg (fun z=>z.2.1) he
  have hh:=x.2.1
  have hi:leadingTag x.val= -2:=by rw [←(Zeros.profile_index hh).2,hs,hn,hk];norm_num
  obtain ⟨_,_,⟨hz,ht⟩,hw,_⟩:=x.2
  exact ⟨⟨⟨hz,ht.symm ▸ zero_lt_one⟩,hh,hw,hx.2.2⟩,hi⟩

open Chart in
theorem negative_start (h : (f,m)∈Lane n) (ha : leadingTag f= -2) :
    ∃ g t, (g,t)∈Lane n ∧ Rect g ∧ leadingTag g= -2 ∧ JoinedIn U f g := by
  obtain ⟨M,hm,he,hj⟩ := Affine.normalize h.2.1
  let a := change M 0 f
  have hM := change_spec M 0 f hm.ne'
  have hz : a 9=0 := he.1
  have ht : leadingTag a= -2 := ((tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm).trans ha
  have hc : a 10≠0 := by
    intro hn
    have hv := Binary.negdef_iff.mp ht 1 0 (.inl one_ne_zero)
    simp [Binary.halfJac,hz,hn] at hv
  have hd := shear_direct hc
  have hp : Pushes (shear a) (offset a) a (process a) := change_spec _ _ _ hd.ne'
  have hl := hj.trans (hp.joined hd hj.target_mem)
  exact ⟨process a,_,lane_push hp hd (lane_push hM hm h),processed hc hz,
    (tags_eq (mk_eq_of_joined hl.joined_subtype)).2.symm.trans ha,hl⟩


theorem least_direct (hz : (f,m)∈Lane n) (ha : leadingTag f= -2) :
    ∃ (p : Raw) (a : Plane), (p.make,a)∈Lane n ∧ JoinedIn U f p.make ∧
      -(1/2)≤p.q ∧ p.q<0 ∧ 0≤(Tests.chart p).score := by
  obtain ⟨g,a,hf,hr,hk,hj⟩ := negative_start hz ha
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
  · refine ⟨rawOf c,a,by rwa [he],by rwa [he],show -(1/2)≤c.q by linarith,hq,?_⟩
    change 0≤c.score
    rw [j.score]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  obtain ⟨p,N,v,hN,hl,hq,ht⟩ := alternate_raw j hq hl hi
  rw [he] at hN
  rcases lt_or_gt_of_ne hN.nonsingular with hn|hn
  · have hp := hN.comp (Tests.map_down p)
    have hs : 0<Affine.determinant (Affine.compose Tests.my N) := by
      rw [det_comp]
      exact mul_pos_of_neg_of_neg (by norm_num [Tests.my,Affine.determinant,wedge]) hn
    exact ⟨Tests.down p,_,lane_push hp hs hf,hj.trans (hp.joined hs hj.target_mem),hl,hq,
      ht.trans_eq (score_down p).symm⟩
  exact ⟨p,_,lane_push hN hn hf,hj.trans (hN.joined hn hj.target_mem),hl,hq,ht⟩

end Chambers.Corners