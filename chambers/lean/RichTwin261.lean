import RichFrame261
import RichShadow261
open Set
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Twin Wheel
variable {P:Base} {r:ℝ} {q:Plane}
structure View (P:Base) (n:Plane) where
  a : Pair
  M : Matrix2
  v : Plane
  direct : 0<determinant M
  pair : Pushes M v (a.form (-a.β)) P.W
  right : act M (1,0)+v=0
  left : act M (-1,0)+v=n
  skeleton : a.Skeleton
  angle : angularTag (a.form 0)=1
  merit : a.quantity<0
  pos : 0<a.β
theorem seen (P:Base) : Tests.At P.W 0 :=
  ⟨(SecWeak.origin ..).1, (SecWeak.origin ..).2.2.symm ▸ zero_lt_one,
    .inl (by rw [field_trace];exact (SecWeak.origin ..).2.1)⟩
theorem Outer.view (h:Outer P r) (hq:vel P.W q=0) (hd:0<det P.W q) (ht:tr P.W q<0) :
    Nonempty (View P q) := by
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
  have hu:= (sign_push (P:=P) ha zero_lt_one (by simpa using hf) hp).mpr h.merit
  exact ⟨⟨a,_,_,he,hf,hp,hq',⟨ha,hy,hi⟩,(a.angle_static 0 _).trans (hj.trans h.angle.2.2),hu,by linarith⟩⟩
theorem Box.skew (h:Box P r) (v:View P q) : v.a.μ≠0 := by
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
theorem Box.vacant (h:Box P r) (hz:vel P.W q=0) (hd:0<det P.W q) (ht:tr P.W q<0) :
    Pair.Absent P.W q := by
  obtain ⟨v⟩:=h.outer.view hz hd ht
  have he:v.a.RailData:=⟨v.skeleton.good,h.skew v,v.skeleton.cross,v.skeleton.delta⟩
  have hx:=he.behind v.angle v.pos v.merit (h.shadow.push v.pair.inverse (det_inv_pos v.direct))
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