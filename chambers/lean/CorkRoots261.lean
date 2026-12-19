import LagunaEmber261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
structure Oars (a:Sheet) (t:ℝ) where
  X:ℝ
  Y:ℝ
  xp:0<X
  yp:0<Y
  p:0<a.P
  prod:a.P*X*Y=a.B+t
  sum:a.P*(Y-X)=a.B-a.P
theorem Side.oars (h:a.Side) (hb:0<a.B+t):Nonempty (Oars a t):=by
  let b:=(a.B-a.P)/a.P
  let e:=(a.B+t)/a.P
  have he:0<e:=div_pos hb h.good.leading
  let z:=Real.sqrt (b^2+4*e)
  have hz:0<z:=Real.sqrt_pos.mpr (by positivity)
  have hz':z^2=b^2+4*e:=Real.sq_sqrt (by positivity)
  have hp:=h.good.leading.ne'
  refine ⟨⟨(z-b)/2,(z+b)/2,by nlinarith only [he,hz,hz'],by nlinarith only [he,hz,hz'],h.good.leading,?_,?_⟩⟩
  · rw [show a.P*((z-b)/2)*((z+b)/2)=a.P*e by linear_combination a.P/4*hz']
    exact mul_div_cancel₀ _ hp
  rw [show (z+b)/2-(z-b)/2=b by ring];exact mul_div_cancel₀ _ hp
namespace Oars
variable (o:Oars a t)
include o
theorem B:0<a.B+t:= (mul_pos (mul_pos o.p o.xp) o.yp).trans_eq o.prod
theorem rate (x:ℝ):a.atTrace x t=a.P*(o.X-x)*(x+o.Y):=by
  change (1-x)*(a.P*x+a.B)+t=_
  linear_combination -o.prod + x*o.sum
theorem less (ht:t≤0):o.X≤1:=by
  have he:=o.rate 1
  simp only [atTrace,sub_self,zero_mul,zero_add] at he
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_left (he.symm.trans_le ht) (add_pos one_pos o.yp)) o.p)
def A:=o.Y/o.X
def data:FourCycles.Params:=⟨a.q,a.C/(a.B+t)^2,o.A,(-1-a.Δ+a.B-2*a.C)/((a.B+t)*a.P*o.X),(2+a.q+a.Δ-a.B+a.C+t)/(a.P*o.X)^2⟩
theorem rootdata:∃ w:(project (a.F t)).Roots,w.params=o.data:=by
  rw [a.pr]
  have hp:=o.p;have hx:=o.xp;have hy:=o.yp
  let w:(a.chart t).Roots:=⟨1/o.X,1/o.Y,by positivity,by positivity,o.B.ne',by
      change a.P-a.B=(a.B+t)*(1/o.Y-1/o.X)
      rw [←o.prod];field_simp;linarith only [o.sum],by
      change a.P*1=(a.B+t)*(1/o.Y)*(1/o.X)
      rw [←o.prod];field_simp⟩
  refine ⟨w,?_⟩
  simp [w,FourCycles.Perko.Chart.Roots.params,chart,Oars.data,A,←o.prod]
  field_simp;trivial
theorem β:Laguna.beta (a.F t)=o.data.β:=by
  obtain ⟨w,hw⟩:=o.rootdata
  rw [Laguna.beta,back_data (by rw [a.pr];exact o.B) w,hw]
theorem ap:0<o.A:=div_pos o.yp o.xp
set_option maxHeartbeats 1300000 in
theorem residue:o.data.β*(1+o.A)*(a.P*o.X)^2*o.Y^2=a.q*a.prod (-o.Y):=by
  have hp:=o.p;have hx:=o.xp;have hy:=o.yp
  have hk:=o.sum
  have ht:=o.prod
  have ha:0<1+o.A:=add_pos one_pos o.ap
  have hv:=congrArg Prod.fst (a.at_point t (neg_ne_zero.mpr hy.ne'))
  simp only [neg_sq] at hv
  rw [←(eq_div_iff (pow_ne_zero _ hy.ne')).mp hv]
  unfold FourCycles.Params.β FourCycles.Params.R FourCycles.Params.xNull
  simp [Oars.data,vel,hom,F,point,show 1+2*a.q=a.P from rfl]
  unfold A
  rw [←ht]
  field_simp
  generalize o.X=u,o.Y=v at hk ht ⊢
  rw [show t=a.P*u*v-a.B by linarith only [ht],show a.B=a.P*(v-u+1) by linarith only [hk]]
  unfold P;ring_nf;simp
end Oars
end Sheet
end Chambers.Sct.Inlet
