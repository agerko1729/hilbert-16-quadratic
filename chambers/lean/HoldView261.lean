import HoldTract261
open Set
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Twin Wheel
variable {P:Base} {r:ℝ} {q:Plane}
structure Locus (P:Base) (n:Plane) where
  a : Pair
  M : Matrix2
  v : Plane
  direct : 0<determinant M
  pair : Pushes M v (a.form (-a.β)) P.W
  right : act M (1,0)+v=0
  left : act M (-1,0)+v=n
  skeleton : a.Skeleton
  angle : angularTag (a.form 0)=1
  pos : 0<a.β
theorem Tract.view (h:Tract P r) (hq:vel P.W q=0) (hd:0<det P.W q) (ht:tr P.W q<0) :
    Nonempty (Locus P q) := by
  have hn:0≠q:=by
    intro e;rw [←e,show tr P.W 0=0 from (SecWeak.origin ..).2.1] at ht;exact lt_irrefl _ ht
  have hs:0<Network.sense P.W 0:=by simp [Network.sense,jac,Base.W,SecWeak.S]
  obtain ⟨a,e,ha,hf⟩:=Adapt.normalize (seen P) hs ⟨hq,hd⟩ hn
  have he:=Adapt.positive (seen P) hs hq hn
  have hp:=Adapt.p_point P.W 0 q
  have hq':=Adapt.q_point P.W 0 q
  change act _ (1,0)+_=0 at hp
  change act _ (-1,0)+_=q at hq'
  have hh : e= -a.β := by
    have hx:=(hf.eigenvalues (1,0)).1
    rw [hp,Pair.rate,show tr P.W 0=0 from (SecWeak.origin ..).2.1] at hx
    linarith
  subst e
  rw [←hq',(hf.eigenvalues _).1,Pair.rate] at ht
  have hz:=Frames.transport hf.inverse h.angle.1
  obtain ⟨hl,hj⟩:=Node.Elliptic.direct_tags hf hz he
  have hy := a.good_degree ha (leading_of_good_infinity hz) (hl.trans h.angle.2.1)
  have hi:= (a.delta_eq (-a.β) 0).trans_ne ((infinity_regular_iff _).mp hz).2
  exact ⟨⟨a,_,_,he,hf,hp,hq',⟨ha,hy,hi⟩,(a.angle_static 0 _).trans (hj.trans h.angle.2.2),by linarith⟩⟩
theorem Tract.skew (h:Tract P r) (v:Locus P q) : v.a.μ≠0 := by
  obtain ⟨p,hhp⟩:=surj_frame v.pair (1,0)
  have hp:=hhp.symm
  have hz:vel (v.a.form (-v.a.β)) p=0:=(frame_zeros v.pair p).mp (by rw [hp];exact (SecWeak.other ..).1)
  have hd:det (v.a.form (-v.a.β)) p<0:=by
    rw [←(v.pair.eigenvalues p).2,hp,show det P.W (1,0)= -P.a from (SecWeak.other ..).2.2]
    exact neg_neg_of_pos h.pos
  have hn:p.2≠0:=by
    rintro hy
    have e:p=(p.1,0):=Prod.ext rfl hy
    rw [e] at hd
    exact hd.not_ge (v.a.regular_axis v.skeleton.good (v.a.axis v.skeleton.good hz hy)).le
  have ht:AlignMark.Forward (v.a.form (-v.a.β)) p:=by
    have hh:=h.front.push v.pair.inverse (det_inv_pos v.direct)
    rwa [←hp,act_add,inv_act _ _ v.pair.nonsingular,add_neg_cancel_right] at hh
  intro he
  have hu: p.1=v.a.ρ:=by simpa [he] using (v.a.other v.skeleton.good hz hn).1
  have hv:=ht (0,1) (by simp) (by simp [ang,hom,Pair.form,he])
  simp [AlignMark.turn,jac,act,wedge,Pair.form,he,hu] at hv
theorem Tract.vacant (h:Tract P r) (hz:vel P.W q=0) (hd:0<det P.W q) (ht:tr P.W q<0) :
    Pair.Absent P.W q := by
  obtain ⟨v⟩:=h.view hz hd ht
  have he:v.a.RailData:=⟨v.skeleton.good,h.skew v,v.skeleton.cross,v.skeleton.delta⟩
  have hx:=he.across v.angle v.pos (h.shadow.push v.pair.inverse (det_inv_pos v.direct))
  have eq : act (inv v.M) q+-act (inv v.M) v.v=(-1,0):=by
    conv_lhs=>enter [1,2];rw [←v.left]
    rw [act_add,inv_act _ _ v.pair.nonsingular,add_neg_cancel_right]
  refine ⟨fun hf=>?_,fun hj=>hx.none (eq ▸ hj.push v.pair.inverse)⟩
  apply Wheel.Safe.pull v.pair.inverse
  rw [eq]
  apply hx.safe
  rw [Node.Focus,trace_jac,determinant_jac] at hf ⊢
  rwa [←(v.pair.eigenvalues _).1,←(v.pair.eigenvalues _).2,v.left]
end Chambers.Sct.Rich
namespace Chambers.Sct.Hold
open Chambers.Affine Wheel Rich
variable {P:Base} {r:ℝ} {f:Coeff} {q:Plane}
theorem tract_companion (h:Rich.Tract P r) : ∃q,vel P.W q=0 ∧ 0<det P.W q ∧ q≠0 := by
  obtain ⟨z,hz,hr⟩:∃z:ℝ,z^2=1 ∧ z*r<0:=by
    rcases lt_or_gt_of_ne h.slope with hb|hb
    · exact ⟨1,by norm_num,by linarith only [hb]⟩
    exact ⟨-1,by norm_num,by linarith only [hb]⟩
  let q:=second P z
  obtain ⟨_,hq,hy⟩:=h.points hz
  have hj:=root_value h.pos h.disc.le hz
  have hv:=scale_live h.root h.surplus h.width hj
  have hp:0<z*q.2:=by
    have hs:=mul_pos_of_neg_of_neg hr (h.reverse hq hy).1
    exact pos_of_mul_pos_right (show 0<r^2*(z*q.2) from by linarith only [hs]) (sq_nonneg r)
  have hm:2*P.a*eigenRoot P z-P.h=z*Real.sqrt (D P):=by
    unfold eigenRoot; rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h.pos.ne')];ring
  have hd:det P.W q=Real.sqrt (D P)*(z*q.2):=by
    change det P.W (pole P (eigenRoot P z))=_
    rw [pole_sign hv hj,hm];unfold q second pole;dsimp;ring
  exact ⟨q,hq,hd.symm ▸ mul_pos (Real.sqrt_pos.mpr h.disc) hp,fun e=>hy (congrArg Prod.snd e)⟩
theorem tract_apex (h:Rich.Tract P r) : Apex (reverse P.W) := by
  obtain ⟨hi,hl,ha⟩:=h.angle
  have hin:¬badInfinity (reverse P.W):=reverse_infty (by rwa [reverse_twice])
  have htag:=opposite_tag hl
  have hang:=opposite_angle ha
  have hs:SimpleZeros (reverse P.W):=by
    intro p hz
    rw [←flipY_twice p] at hz ⊢
    rw [reverse_area];exact h.simple _ ((reverse_zero _ _).mp hz)
  have hr:Rotor (reverse P.W):=by rw [←Base.op_eq];exact SecWeak.rotor ..
  have hd:0<det (reverse P.W) 0:=by rw [←Base.op_eq];exact (seen P.op).det
  have ht:tr (reverse P.W) 0=0:=by rw [←Base.op_eq];exact (SecWeak.origin ..).2.1
  refine ⟨hr,hd,ht,hin,htag,hang,hs,?_,?_⟩
  · intro p hz hb he
    have hn:flipY p≠0:=fun e=>he (by rw [←flipY_twice p,e,flipY_zero])
    rw [←flipY_twice p] at hz hb ⊢
    rw [reverse_area] at hb
    rw [reverse_mark]
    have hh:=(reverse_zero _ _).mp hz
    have ht:=h.last hh hb hn
    exact ⟨neg_pos.mpr ht,absence (h.vacant hh hb ht)⟩
  obtain ⟨q,hq,hj,hn⟩:=tract_companion h
  have hv:flipY q≠0:=fun e=>hn (by rw [←flipY_twice q,e,flipY_zero])
  exact Node.Elliptic.same_testable hs hin hd hv ((reverse_zero _ _).mpr hq)
    (by rw [reverse_area];exact hj) (by rw [reverse_mark];exact neg_pos.mpr (h.last hq hj hn))
end Chambers.Sct.Hold