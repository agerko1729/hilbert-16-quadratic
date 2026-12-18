import ReedFocal261
import ReedClock261

/-! Affine secant normalization of a
    one-well field near zero trace. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open Chambers.Affine
open Ascend.Basin.Turn (central translate)
def view (w:Site) (n m:Plane):View:=(central (decode w) n,m-n)
variable {n:Plane}
theorem found (h:Well (decode v)) (he:onlyAt (F v) n):∃m,Crest v m:=by
  by_contra! hn
  have hh:= (Zeros.index_sum (leading_of_good_infinity (infinite_good h.mode)) he.simple).2
  have hz:zeros (F v)={n}:=by
    ext x;constructor
    · intro h
      by_contra! hh;exact hn _ ⟨h,he.2.2 _ h hh⟩
    intro h;rw [mem_singleton_iff.mp h];exact he.1
  rw [hz,ncard_singleton,tag h.mode] at hh
  omega
theorem residual (h:onlyAt (F v) n):Pushes Id2 (-n) (F v) (central (decode v) n):=
  translate ((Ascend.evalu ..).trans h.1)
theorem laws (h:onlyAt (F v) n) (x:Plane):
    vel (central (decode v) n) x=vel (F v) (x+n) ∧ tr (central (decode v) n) x=tr (F v) (x+n) ∧
      det (central (decode v) n) x=det (F v) (x+n):=by
  have hh:=residual h
  simpa only [act_id,add_neg_cancel_right] using And.intro (hh.forward (x+n)) (hh.eigenvalues (x+n))
theorem valid (h:Well (decode v)) (he:onlyAt (F v) n) (hm:Crest v m)
    (h₁:0<n.2) (h₂:n.2<m.2):(view v n m).Valid:=by
  let w:=central (decode v) n
  have hc:=laws he
  have hs:Node.Elliptic.Sole w:=by
    have h:=hc 0
    rw [zero_add] at h
    refine ⟨h.1.trans he.1,he.2.1.trans_eq h.2.2.symm,fun x hx hn=>?_⟩
    have hz:x+n≠n:=fun e=>hn (add_eq_right.mp e)
    exact (hc x).2.2.trans_lt (he.2.2 _ ((hc x).1.symm.trans hx) hz)
  have hl:LeadingRegular w:=by
    intro p hp
    have hh:hom w p 0=hom (F v) p 0:=by simpa only [act_id] using (residual he).boundary p
    rw [hh];exact leading_of_good_infinity (infinite_good h.mode) _ hp
  have ho:n.1<m.1:=by
    have hm' :m.1=(decode v).xNull m.2:=congrArg Prod.fst (hm.form h)
    have hn' :n.1=(decode v).xNull n.2:=congrArg Prod.fst (null h.mode he.1).1
    rw [hm',hn',Params.xNull_eq,Params.xNull_eq,div_lt_div_iff₀ h₁ (h₁.trans h₂)]
    have ha:=h.mode.1
    have hq:=h.mode.2.2.1
    have hp:0<(decode v).t:=by unfold Params.t;positivity
    exact mul_lt_mul_of_neg_left h₂ (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hp)
  refine ⟨hs,hl,rfl,h₁,h.mode.2.2.1,h.mode.2.2.2,sub_pos.mpr h₂,?_,?_,?_⟩
  · simpa only [View.f,View.u,view,sub_add_cancel,hm.eval] using (hc (m-n)).1
  · simpa [View.gain,View.f,View.u,view,Ascend.Basin.Turn.central] using sub_pos.mpr ho
  intro x hx
  rcases eq_or_ne x 0 with he'|he'
  · exact .inl he'
  have h':Crest v (x+n):=⟨(hc x).1.symm.trans hx,(hc x).2.2.symm.trans_lt (hs.2.2 x hx he')⟩
  exact .inr (eq_sub_of_add_eq (h'.unique h hm))
theorem related (k:Peak v a) (hz:(decode v).α=0) (he:(view v (a v) m).Valid):
    ∃ c>0,(view v (a v) m).out.first=c*Fade.score (decode v):=by
  let r:=view v (a v) m
  let p:=decode v
  obtain ⟨ha,hw⟩:=Fade.focus k hz
  have h₀:tr r.f 0=0:=by
    have h:=((translate k.eval).eigenvalues (a v)).1
    rw [act_id,add_neg_cancel] at h
    exact h.trans ((Ascend.trace ..).symm.trans (k.trace_eq.mpr hz))
  have hs:=Rotate.first he h₀
  have hp:Hopf.first r.f 0=Hopf.first (Bautin.model p) (Ascend.vertex p):=by
    change Hopf.first (central p (a v)) 0=_
    rw [centered_first,ha];rfl
  have hb:0<Rotate.square (Rotate.Z r):=Rotate.square_pos (Rotate.active he)
  have hΩ:0<Rotate.Ω r:=Rotate.frequency he
  have hω:0<Ascend.omega p:=Mark.rate hw
  have ht:=hw.pos
  have hu:=hw.kp
  have hh:=hw.beta
  let c:=Rotate.square (Rotate.Z r)*p.A*(p.k*(1+p.A)^2*p.β)/((Rotate.Ω r)^2*(Ascend.omega p)^3)
  change 0<p.A at ht
  change 0<p.k at hu
  change 0<p.β at hh
  refine ⟨c,by unfold c;positivity,?_⟩
  change Rotate.square (Rotate.Z r)*Hopf.first r.f 0=(Rotate.Ω r)^2*r.out.first at hs
  rw [hp] at hs
  change r.out.first=c*Fade.score p
  unfold c
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linear_combination -(Ascend.omega p)^3*hs+Rotate.square (Rotate.Z r)*Mark.label (p:=p) hw
end Chambers.Sct.Jump.Reed
