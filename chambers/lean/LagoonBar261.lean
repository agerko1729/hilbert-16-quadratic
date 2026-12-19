import LagoonReef261

/-! Compactifying the residual roots by their inverse spacings
    gives a collar with two linear inequalities. The normalized
    secant field stays smooth even at both zero spacings. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
abbrev Bar:=Plane × Plane
namespace Bar
variable (X:Bar)
def r:=X.1.1
def z:=X.1.2
def m:=X.2.1
def n:=X.2.2
def M:=X.m*X.n
def q:=X.M/(1-X.r)
def pole (x:ℝ):=1+(1-X.r)/(X.z*x)
def sheet:Sheet:=((X.q,X.r),(X.pole X.m,X.pole X.n))
def A:=(1+X.z*X.m)*(1+X.z*X.n)/X.r
def B:=(X.z-X.m)*(X.z-X.n)/X.r
def hh:=((1+X.z*X.m)*(X.z-X.n)+(1+X.z*X.n)*(X.z-X.m))/X.r
def D:=(X.z*(1+X.r-X.M)-X.m-X.n)/X.r
def base:Base:=(((X.A,X.B),(X.hh,X.D)),0)
def anchor:=X.sheet.arm X.r
def read (r z i w:ℝ):Bar:=((r,z),((1-r)/(z*(i-1)),(1-r)/(z*(w-1))))
structure Clearance:Prop where
  r:0<X.r
  low:X.r<1
  z:0<X.z
  excess:X.M<1-X.r
  chord:X.z*X.m<X.r+X.M
def gap:Prop:=0<X.n ∧ X.n<X.m
def Valid:Prop:=X.Clearance ∧ X.gap
def state (f:Coeff):=X.Valid ∧ X.base.first<0 ∧ X.sheet.ashore ∧ X.sheet.bears f
def edge (f:Coeff):=∃ᶠ Y in 𝓝 X,Y.state f
@[fun_prop] theorem cr:Continuous r:=continuous_fst.fst
@[fun_prop] theorem cz:Continuous z:=continuous_fst.snd
@[fun_prop] theorem cm:Continuous m:=continuous_snd.fst
@[fun_prop] theorem cn:Continuous n:=continuous_snd.snd
@[fun_prop] theorem cM:Continuous M:=cm.mul cn
theorem cbase (h:X.r≠0):ContinuousAt base X:=by unfold base A B hh D;fun_prop
theorem first_cont (h:X.r≠0):ContinuousAt (fun X:Bar=>X.base.first) X:=by
  have hc:Continuous (fun P:Base=>P.first):=by unfold Base.first SecWeak.ell Base.a Base.b Base.d Base.h;fun_prop
  exact hc.continuousAt.comp (X.cbase h)
theorem closed (f:Coeff):IsClosed {X:Bar|X.edge f}:=by
  have he:{X:Bar|X.edge f}=closure {X:Bar|X.state f}:=by ext;exact mem_closure_iff_frequently.symm
  rw [he];exact isClosed_closure
variable {X}
theorem Clearance.near (h:X.Clearance):∀ᶠ Y in 𝓝 X,Y.Clearance:=by
  filter_upwards [cr.continuousAt.eventually_const_lt h.r,cr.continuousAt.eventually_lt_const h.low,
    cz.continuousAt.eventually_const_lt h.z,cM.continuousAt.eventually_lt (continuous_const.sub cr).continuousAt h.excess,
    (cz.mul cm).continuousAt.eventually_lt (cr.add cM).continuousAt h.chord] with Y hr hl hz he hc
  exact ⟨hr,hl,hz,he,hc⟩
theorem Valid.cs (h:X.Valid):ContinuousAt sheet X:=by
  have hm:=mul_ne_zero h.1.z.ne' (h.2.1.trans h.2.2).ne'
  have hn:=mul_ne_zero h.1.z.ne' h.2.1.ne'
  have hr:=sub_ne_zero.mpr h.1.low.ne'
  unfold sheet q pole;fun_prop
theorem Valid.site (h:X.Valid):X.sheet.Site X.r (X.pole X.m):=by
  have hp:=sub_pos.mpr h.1.low
  have hn:=h.2.1
  have hm:=hn.trans h.2.2
  have hz:=h.1.z
  have hq:X.q∈Ioo 0 1:=⟨div_pos (mul_pos hm hn) hp,(div_lt_one hp).mpr h.1.excess⟩
  have hi:X.sheet.Inner:=⟨h.1.r,h.1.low,lt_add_of_pos_right _ (div_pos hp (mul_pos hz hm))⟩
  have hv:X.pole X.m<X.pole X.n:=by
    unfold pole;gcongr;exact h.2.2
  refine ⟨hi.valid hq hv,hi,.inr ⟨rfl,rfl,?_⟩⟩
  rw [Sheet.sigma]
  change 1-X.r-(X.pole X.m-1)*(X.q+(1-X.q)*X.r)<0
  have ha:X.q+(1-X.q)*X.r=X.r+X.M:=by unfold q;field_simp;ring
  rw [ha,pole,add_sub_cancel_left,div_mul_eq_mul_div,sub_neg,lt_div_iff₀ (mul_pos hz hm)]
  exact mul_lt_mul_of_pos_left h.1.chord hp
theorem Valid.tilt (h:X.Valid):X.anchor.α=X.z:=by
  have hq:=h.site.ratio
  change X.anchor.α^2=(1-X.r)/(X.q*(X.pole X.m-1)*(X.pole X.n-1)) at hq
  have hp:=sub_pos.mpr h.1.low;have hy:=h.2.1;have hm:=hy.trans h.2.2;have hz:=h.1.z
  simp only [q,M,pole,add_sub_cancel_left] at hq
  field_simp at hq
  have he:0<X.anchor.α:=div_pos hp h.site.good.frequency
  nlinarith only [hq,he,hz]
theorem model {e:Sec} (h:e.Live) (hz:e.α=X.z) (hr:e.r=X.r) (hd:e.d=X.D) (hq:e.q*(1-X.r)=X.M):
    X.base=e.model:=by
  have hv:X.r≠0:=hr ▸ h.1.ne'
  have hj:e.q*e.idx= -X.M*(1+X.z^2)/X.r:=by
    rw [Sec.idx,Sec.m,hz,hr,←hq];ring
  have ha:e.A=X.A:=by rw [Sec.A,Sec.idx,Sec.m,hz,hd,hr];unfold D A M;field_simp;ring
  have hb:e.B=X.B:=by rw [Sec.B,hj,hz,hd];unfold D B M;field_simp;ring
  have hc:e.C+e.d=X.hh:=by rw [Sec.C,hj,ha,hz,hd];unfold D hh A M;field_simp;ring
  rw [Sec.model,ha,hb,hc,hd];rfl
theorem Valid.field (h:X.Valid):X.base=X.anchor.model:=by
  have hp:=sub_pos.mpr h.1.low;have hy:=h.2.1;have hm:=hy.trans h.2.2;have hz:=h.1.z;have hr:=h.1.r
  apply model h.site.live h.tilt rfl _ (div_mul_cancel₀ _ hp.ne')
  have ht:X.anchor.d*X.r=X.anchor.α*((1+X.q)*(1+X.r)-X.q*(X.pole X.m+X.pole X.n)):=h.site.saddle_rate
  rw [h.tilt] at ht
  apply (eq_div_iff hr.ne').mpr
  change X.anchor.d*X.r=_
  rw [ht];unfold q M pole;field_simp;ring
end Bar
end Lagoon
end Chambers.Sct.Inlet
