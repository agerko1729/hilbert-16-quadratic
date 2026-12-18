import HoldMap261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall
open Params (Seed)
variable {f:Coeff} {m r s z:ℝ}
theorem ordered_pair {a d:ℝ} (hs:0<a) (hd:4*d<a^2):∃v b:ℝ,v+b=a ∧ v*b=d ∧ |v|<b:=by
  let e:=Real.sqrt (a^2-4*d)
  have he:0<e:=Real.sqrt_pos.mpr (sub_pos.mpr hd)
  have heq:e^2=a^2-4*d:=Real.sq_sqrt (sub_pos.mpr hd).le
  refine ⟨(a-e)/2,(a+e)/2,by ring,by nlinarith only [heq],?_⟩
  rw [abs_lt];constructor <;> linarith only [hs,he]
theorem decode (h:Stop f (form m r s z) r):∃p:Params,p.Seed ∧ p.m=m ∧ p.r=r ∧ p.s=s ∧ |p.v|<p.b ∧ 0<p.j:=by
  obtain ⟨ht,hq⟩:=pivot h
  have hr:=h.toShut.contrary h.height
  rw [axis] at hr
  have hm:=left_ne_zero_of_mul hq.ne'
  have hj:=right_ne_zero_of_mul hq.ne'
  let a:= -n m*r/((n m+s)*m)
  let d:=s/((n m+s)*m^2)
  have hn:=npos m
  have he:0<a:=by
    have hh:a= -(r*m)*n m/((n m+s)*m^2):=by unfold a;field_simp
    rw [hh];exact div_pos (mul_pos (neg_pos.mpr hr) hn) (mul_pos ht (sq_pos_of_ne_zero hm))
  have hd:4*d<a^2:=by
    have hh:a^2-4*d=Rich.D (form m r s z)/((n m+s)^2*m^2):=by
      unfold a d;rw [disc];field_simp
    exact sub_pos.mp (hh.symm ▸ div_pos h.two (mul_pos (sq_pos_of_pos ht) (sq_pos_of_ne_zero hm)))
  obtain ⟨v,b,hv,hb,hj'⟩:=ordered_pair he hd
  have hb':0<b:=(abs_nonneg _).trans_lt hj'
  let p:Params:=(s/(n m+s),v,b)
  have hi:p.i=n m/(n m+s):=by unfold Params.i Params.k p;dsimp only;field_simp;ring
  have hk:p.k=(v*b)*m^2:=by rw [hb];change s/(n m+s)=d*m^2;unfold d;field_simp
  have hv':v≠0:=left_ne_zero_of_mul (hb.trans_ne (div_ne_zero hj (mul_ne_zero ht.ne' (pow_ne_zero 2 hm))))
  have hs:p.Seed:=by
    refine ⟨?_,hb',hi.symm ▸ div_pos hn ht⟩
    rw [hk];change 0<v*b*m^2*v
    rw [show v*b*m^2*v=v^2*b*m^2 by ring]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hv') hb') (sq_pos_of_ne_zero hm)
  have hs':p.m=m:=by
    have hsq:p.m^2=m^2:=by rw [hs.square,hk];change (v*b)*m^2/(v*b)=m^2;field_simp
    have hpos:0<m*p.m:=by
      unfold Params.m;rw [←mul_div_assoc]
      exact div_pos (by change 0<m*(s/(n m+s));rw [←mul_div_assoc];exact div_pos hq ht) hs.length
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he
    · exact he
    rw [he] at hpos;nlinarith only [hpos,sq_nonneg m]
  have hr':p.r=r:=by
    rw [Params.r,Params.Z,hs',hi,show p.v+p.b=a from hv]
    unfold a;field_simp
  have he':p.s=s:=by
    rw [Params.s,hs',hi,show p.k=s/(n m+s) from rfl];field_simp
  refine ⟨p,hs,hs',hr',he',hj',?_⟩
  have hp:p.base z=form m r s z:=by rw [Params.base,hs',hr',he']
  have hv:0<Rich.w (p.base z) p.r:=by rw [hp,hr'];exact h.span
  rw [hs.width] at hv
  have hB:0<p.B:=add_pos zero_lt_one hs.pos
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hs.center).mp hv) (mul_nonneg (sq_nonneg _) hB.le)
end Chambers.Sct.Hold.Wall