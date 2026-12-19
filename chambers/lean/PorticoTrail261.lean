import PorticoRidge261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Ridge
open Data (P H R model score)
variable {u v A B k l:ℝ}
def amplitude (k l u v:ℝ):=((k-1)*(2+v*(v-u))+(l+1)*(2+u*(u-v)))/(u+v)^3
def bias (k l u v:ℝ):=((k+l)*(u-v)+2*u*v*((k-1)*v-(l+1)*u))/(u+v)^3
lemma unlock (hv:u+v≠0) (hl:left u v A B=k) (hr:right u v A B=l):
    amplitude k l u v=A ∧ bias k l u v=B:=by
  rw [←hl,←hr];unfold amplitude bias left right box Data.c
  constructor <;>field_simp <;>ring
lemma lock (hv:u+v≠0):
    left u v (amplitude k l u v) (bias k l u v)=k ∧ right u v (amplitude k l u v) (bias k l u v)=l:=by
  unfold amplitude bias left right box Data.c
  constructor <;>field_simp <;>ring
structure Trail where
  k:ℝ
  l:ℝ
  hk:0<k
  hl:0<l
  U:ℝ→ℝ
  V:ℝ→ℝ
namespace Trail
variable {T:Trail}
def i (T:Trail) (t:ℝ):=amplitude T.k T.l (T.U t) (T.V t)
def j (T:Trail) (t:ℝ):=bias T.k T.l (T.U t) (T.V t)
def here (T:Trail) (t:ℝ):=box (T.U t) (T.V t) (T.i t) (T.j t)
def next (T:Trail) (t:ℝ):=price (T.U t) (T.V t) (T.i t) (T.j t)
def middle (T:Trail) (t:ℝ):=T.j t/T.i t
def opening (T:Trail) (t:ℝ):=P (T.here t) (T.middle t)
structure Step (T:Trail) (t s:ℝ):Prop where
  pos:0<s
  up:0≤T.U t
  vp:0≤T.V t
  sum:0<T.U t+T.V t
  ud:HasDerivAt T.U (-s*T.V t*(1+(T.U t)^2)) t
  vd:HasDerivAt T.V (-s*T.U t*(1+(T.V t)^2)) t
variable {s:ℝ}
lemma Step.left (h:T.Step t s):0<Ridge.left (T.U t) (T.V t) (T.i t) (T.j t):=(lock h.sum.ne').1.symm ▸ T.hk
lemma Step.right (h:T.Step t s):0<Ridge.right (T.U t) (T.V t) (T.i t) (T.j t):=(lock h.sum.ne').2.symm ▸ T.hl
set_option maxHeartbeats 1500000 in
lemma Step.both (h:T.Step t s):HasDerivAt T.i (s*(T.i t*(4+T.U t*T.V t)-(T.here t).c)) t ∧
    HasDerivAt T.j (s*2*T.i t*(T.U t-T.V t)) t:=by
  let u:=h.ud
  let v:=h.vd
  let W:=(u.fun_add v).fun_pow 3
  have hn: (T.U t+T.V t)^3≠0:=pow_ne_zero _ h.sum.ne'
  have ha:=((((v.fun_mul (v.fun_sub u)).const_add 2).const_mul (T.k-1)).fun_add
    (((u.fun_mul (u.fun_sub v)).const_add 2).const_mul (T.l+1))).fun_div W hn
  have hb:=(((u.fun_sub v).const_mul (T.k+T.l)).fun_add
    (((u.const_mul 2).fun_mul v).fun_mul ((v.const_mul (T.k-1)).fun_sub (u.const_mul (T.l+1))))).fun_div W hn
  have hv:=h.sum.ne'
  constructor
  · apply ha.congr_deriv
    simp only [here,box,Data.c,i,j,amplitude,bias,Nat.cast_ofNat,Nat.reduceSub]
    field_simp;ring
  apply hb.congr_deriv
  simp only [i,amplitude,Nat.cast_ofNat,Nat.reduceSub]
  field_simp;ring
lemma Step.angle (h:T.Step t s) (hi:T.i t≠0):HasDerivAt T.middle (s*speed (T.U t) (T.V t) (T.middle t)) t:=by
  apply (h.both.2.fun_div h.both.1 hi).congr_deriv
  unfold middle speed here box Data.c;field_simp;ring
set_option maxHeartbeats 1000000 in
lemma Step.ode (h:T.Step t s):HasDerivAt T.here (s • T.next t) t:=by
  let u:=h.ud
  let v:=h.vd
  let i:=h.both.1
  let j:=h.both.2
  have ha:HasDerivAt (fun r=>(T.here r).a) (s*(T.next t).a) t:=by
    apply ((i.fun_neg.fun_mul u).fun_mul v).congr_deriv
    simp only [here,next,box,price,Data.a,Data.c];ring
  have hb:HasDerivAt (fun r=>(T.here r).b) (s*(T.next t).b) t:=by
    apply ((j.const_mul 2).const_add 1).congr_deriv
    simp only [next,price,Data.b];ring
  have hc:HasDerivAt (fun r=>(T.here r).c) (s*(T.next t).c) t:=by
    apply ((i.fun_mul (((u.const_mul 2).fun_mul v).const_sub 1)).fun_add (j.fun_mul (v.fun_sub u))).congr_deriv
    simp only [here,next,box,price,Data.c];ring
  have hd:HasDerivAt (fun r=>(T.here r).d) (s*(T.next t).d) t:=by
    apply ((((i.fun_mul (u.fun_sub v)).fun_add ((u.fun_mul v).fun_mul j)).sub_const 1).fun_sub (j.const_mul 2)).congr_deriv
    simp only [here,next,box,price,Data.c,Data.b,Data.d];ring
  exact (ha.prodMk hb).prodMk (hc.prodMk hd)
lemma Step.da (h:T.Step t s):HasDerivAt (fun r=>(T.here r).a) (s*(T.next t).a) t:=h.ode.fst.fst
lemma Step.db (h:T.Step t s):HasDerivAt (fun r=>(T.here r).b) (s*(T.next t).b) t:=h.ode.fst.snd
lemma Step.dc (h:T.Step t s):HasDerivAt (fun r=>(T.here r).c) (s*(T.next t).c) t:=h.ode.snd.fst
lemma Step.dd (h:T.Step t s):HasDerivAt (fun r=>(T.here r).d) (s*(T.next t).d) t:=h.ode.snd.snd
lemma Step.opens (h:T.Step t s) (hi:T.i t≠0):HasDerivAt T.opening
    (s*rise (T.U t) (T.V t) (T.i t) (T.j t) (T.middle t)) t:=by
  let z:=h.angle hi
  apply (((h.da.fun_mul (z.fun_pow 2)).fun_add (h.db.fun_mul z)).fun_add h.dc).congr_deriv
  simp [rise,P,here,next,Data.a,Data.b,Data.c];ring
lemma same (h:T.i t≠0):T.j t=T.i t*T.middle t:=by unfold middle;field_simp
end Trail
end Ridge
end Chambers.Portico
