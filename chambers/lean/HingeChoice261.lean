import HingeReject261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {c:ℝ}
open FourCycles Confinement One.Stable Ascend
open Tests (Ceiling)
def Hot (f:Coeff) (z:Plane):=vel f z=0 ∧ Chambers.det f z<0 ∧ 0<tr f z ∧ Aligned f z
theorem Hot.push (hz:Hot f z) (h:Pushes M u f g) (hd:0<determinant M):Hot g (act M z+u):=
  ⟨zero_push h hz.1,(h.eigenvalues z).2.trans_lt hz.2.1,hz.2.2.1.trans_eq (h.eigenvalues z).1.symm,hz.2.2.2.push h hd⟩
theorem Hot.near (hz:Hot f z):∀ᶠg in 𝓝 f,∃a,Hot g a:=by
  obtain ⟨a,ha⟩:=Zeros.branch_exists hz.1 hz.2.1.ne
  have hv:Tendsto (fun g:Coeff=>(g,a g)) (𝓝 f) (𝓝 (f,z)):=by
    rw [←ha.start];exact continuousAt_id.prodMk ha.continuous
  filter_upwards [ha.solves,hv.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const hz.2.1),
    hv.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt hz.2.2.1),hv.eventually hz.2.2.2.near] with g ha hb hc hd
  exact ⟨_,ha,hb,hc,hd⟩
def Strict (p:Raw):= -(1/2)<p.q ∧ p.q<0 ∧ 0<(Tests.chart p).score ∧ p.B≠0 ∧ p.g≠0
def Target (g:Coeff) (m:Plane):=
    (∃b:Params,g=Bautin.model b ∧ LeastSide b ∧ 0<tr g m) ∨
      ∃b:DoubleParams,g=(Rock.pos b).make ∧ b.SmallRegion
def Pick (f:Coeff) (m:Plane):=∃(c:ℝ) (M:Matrix2) (u:Plane) (g:Coeff),
    c≠0 ∧ Pushes M u (c • f) g ∧ 0<(act M m+u).2 ∧ Target g (act M m+u)
theorem zero_smul (he:vel f m=0) (c:ℝ):vel (c • f) m=0:=by rw [vel,smul_hom,show hom f m 1=0 from he,smul_zero]
set_option maxHeartbeats 1100000 in
theorem select (hs:Strict p) (ht:0<tr p.make m) (he:vel p.make m=0) (hm:0<m.2)
    (hn:Enough p.make m) (hz:Hot p.make z):Pick p.make m:=by
  obtain ⟨hl,hq,ha,hb,hg⟩:=hs
  have hh:m∈(Tests.chart p).field.marks:=by
    rw [←Tests.spec]
    change ((field p.make).nest m).Nonempty
    by_contra! hh
    have hk:=hn.me he
    rw [sizes,hh,encard_empty] at hk
    norm_num at hk
  have hv:p.B*(1+2*p.q)*p.g≠0:=mul_ne_zero (mul_ne_zero hb (by linarith only [hl])) hg
  rcases ChamberCorners.all_roots hh hm hv with ⟨⟨w⟩⟩|⟨⟨w⟩⟩
  · have h:=Ascend.push_model w
    have hy:0<(act (Ascend.matrix w) m+0).2:=by rw [Ascend.mat];exact Tests.Roots.mot w hm
    have hp:LeastSide w.params:=⟨div_pos w.hr w.hs,hl,hq,least_strict w hl hq ha⟩
    have hd:0<determinant (Ascend.matrix w)*w.change.scale:=Corners.sign_frame w.hs w.change.nz rfl
    rcases lt_or_gt_of_ne w.change.nz with hv|hv
    · exfalso
      apply rejects hp (zero_push h (zero_smul he _)) hy _ ((hn.scaled w.change.nz).push h)
        (zero_push h (zero_smul hz.1 _)) _ _ (hz.2.2.2.twist h hd)
      · rw [(h.eigenvalues m).1,smul_tr];exact mul_neg_of_neg_of_pos hv ht
      · rw [(h.eigenvalues z).2,smul_det];exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero w.change.nz) hz.2.1
      rw [(h.eigenvalues z).1,smul_tr];exact mul_neg_of_neg_of_pos hv hz.2.2.1
    refine ⟨_,_,_,_,w.change.nz,h,hy,.inl ⟨_,rfl,hp,?_⟩⟩
    rw [(h.eigenvalues m).1,smul_tr];exact mul_pos hv ht
  have hy:0<(act (Tests.Both.matrix w) m+0).2:=by rw [Tests.Both.mat,w.ordinate];exact div_pos hm w.hr
  have hp:w.params.SmallRegion:=⟨Tests.Both.regular w (.inl hq) (by linarith only [hl]),hl,hq,
    pos_of_mul_pos_left (ha.trans_eq w.L_score.symm) (by positivity)⟩
  exact ⟨_,_,_,_,w.change.nz,Tests.Both.push w,hy,.inr ⟨_,rfl,hp⟩⟩

end Chambers.Hinge
