import SkiesCoastLarger261
import DuplexDomain261
open Set
noncomputable section
namespace Chambers.Skies.Median.Coast
open FourCycles (Params)
open Fence.Two (quartic value)
variable {p:Params} {m:Plane}
theorem axis (h:p.saddleRange) (he:p.field.eval m=0):
    m.2≠0 ∧ m.1=p.xNull m.2 ∧ p.R m.2=0 ∧ p.field.trace m=p.h m.2:=by
  have h₀ := congrArg Prod.snd he
  rw [p.field_eval] at h₀
  change m.1*m.2+p.A/(1+2*p.q)=0 at h₀
  have hv : m.2≠0 := by
    intro hh
    rw [hh,mul_zero,zero_add] at h₀
    exact div_ne_zero h.1.ne' h.2.2.2 h₀
  have ha : m.1=p.xNull m.2 := by
    rw [p.xNull_eq,eq_div_iff hv]
    simp only [Params.t,div_eq_mul_inv] at *
    linarith
  refine ⟨hv,ha,?_⟩
  have hb:m=(p.xNull m.2,m.2):=Prod.ext ha rfl
  rw [hb,p.field_nullcline hv] at he
  exact ⟨congrArg Prod.fst he,by rw [hb,p.trace_nullcline hv h.2.2.2]⟩
theorem damping (h:p.saddleRange) (he:p.field.eval m=0) (hy:m.2<0):
    ∃u>0,p.field.trace m=u*(m.2+1):=by
  refine ⟨(m.2-p.A)/m.2,div_pos_of_neg_of_neg (sub_neg.mpr (hy.trans h.1)) hy,?_⟩
  rw [(axis h he).2.2.2,Params.h];ring
structure Row (p:Params) where
  a:ℝ
  b:ℝ
  c:ℝ
  d:ℝ
  low:a< -1
  ab:a<b
  bc:b<c
  left: -1<c
  right:c<0
  top:0<d
  ra:p.R a=0
  rb:p.R b=0
  rc:p.R c=0
  rd:p.R d=0
theorem Row.quad (r:Row p) (x:ℝ):
    quartic p x=p.C*(x-r.a)*(x-r.b)*(x-r.c)*(x-r.d):=by
  let q:=fun x:ℝ=>p.C*x^3+(p.e+p.C*r.a)*x^2+
    (p.j-p.A*p.t+(p.e+p.C*r.a)*r.a)*x+
    (p.j-p.A*p.t+(p.e+p.C*r.a)*r.a)*r.a-(1-p.A)*(p.A*p.t)
  let f:=fun x:ℝ=>p.C*x^2+(p.e+p.C*r.a+p.C*r.b)*x+
    (p.j-p.A*p.t+(p.e+p.C*r.a)*r.a)+(p.e+p.C*r.a+p.C*r.b)*r.b
  have hu:=r.bc.trans r.right
  have hv:=r.right.trans r.top
  have ha (y:ℝ):quartic p y=(y-r.a)*q y:=by
    rw [show quartic p y=(y-r.a)*q y+quartic p r.a by unfold quartic q;ring,
      value (r.ab.trans hu).ne,r.ra,mul_zero,add_zero]
  have hb (y:ℝ) (hy:r.a<y) (hn:y≠0) (he:p.R y=0):q y=0:=by
    have hi:=ha y;rw [value hn,he,mul_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (sub_ne_zero.mpr hy.ne')
  have hc (y:ℝ):q y=(y-r.b)*f y:=by
    rw [show q y=(y-r.b)*f y+q r.b by unfold q f;ring,hb _ r.ab hu.ne r.rb,add_zero]
  have hd (y:ℝ) (hy:r.b<y) (hn:y≠0) (he:p.R y=0):f y=0:=by
    have hi:=hb y (r.ab.trans hy) hn he;rw [hc] at hi
    exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr hy.ne')
  have he (y:ℝ):f y=(y-r.c)*(p.C*(y+r.c)+p.e+p.C*r.a+p.C*r.b):=by
    rw [show f y=(y-r.c)*(p.C*(y+r.c)+p.e+p.C*r.a+p.C*r.b)+f r.c by unfold f;ring,
      hd _ r.bc r.right.ne r.rc,add_zero]
  have hi:=hd _ (r.bc.trans hv) r.top.ne' r.rd;rw [he] at hi
  have hg:=(mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr hv.ne')
  rw [ha,hc,he,show p.C*(x+r.c)+p.e+p.C*r.a+p.C*r.b=p.C*(x-r.d) by linarith only [hg]];ring
theorem Row.β (r:Row p) (ha:0<p.A) (hc:p.C<0):∃u>0,p.β=u*(r.b+1):=by
  have ht:=r.quad (-1)
  rw [value (by norm_num)] at ht
  have hl:=sub_pos.mpr r.low
  have hm:=sub_neg.mpr r.left
  have hn: -1-r.d<0:=by linarith only [r.top]
  let s:= -p.C*(-1-r.a)*((-1-r.c)*(-1-r.d))
  have hs:0<s:=mul_pos (mul_pos (neg_pos.mpr hc) hl) (mul_pos_of_neg_of_neg hm hn)
  refine ⟨s/(1+p.A),div_pos hs (add_pos zero_lt_one ha),?_⟩
  rw [Params.β,div_mul_eq_mul_div]
  congr 1
  unfold s;linarith only [ht]
end Chambers.Skies.Median.Coast