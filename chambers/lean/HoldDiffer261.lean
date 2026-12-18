import HoldInterval261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall
open Chambers.Affine
variable {x:ℝ→Plane} {v:Plane} {t:ℝ}
theorem act_diff (A:Matrix2) (h:HasDerivAt x v t):HasDerivAt (fun t=>act A (x t)) (act A v) t:=by
  have hx:HasDerivAt (fun t=>(x t).1) v.1 t:=h.fst
  have hy:HasDerivAt (fun t=>(x t).2) v.2 t:=h.snd
  exact ((hx.const_mul _).add (hy.const_mul _)).prodMk ((hx.const_mul _).add (hy.const_mul _))
theorem act_moving {A:ℝ→Matrix2} {M:Matrix2} (h:HasDerivAt A M t) (hx:HasDerivAt x v t):
    HasDerivAt (fun t=>act (A t) (x t)) (act M (x t)+act (A t) v) t:=by
  have c:HasDerivAt (fun t=>(x t).1) v.1 t:=hx.fst
  have d:HasDerivAt (fun t=>(x t).2) v.2 t:=hx.snd
  have ha:HasDerivAt (fun t=>(A t).1) M.1 t:=h.fst
  have hb:HasDerivAt (fun t=>(A t).2) M.2 t:=h.snd
  have he (a b:ℝ→ℝ) (u w:ℝ) (ha:HasDerivAt a u t) (hb:HasDerivAt b w t):
      HasDerivAt (fun t=>a t*(x t).1+b t*(x t).2) (u*(x t).1+w*(x t).2+(a t*v.1+b t*v.2)) t:=by
    apply ((ha.mul c).add (hb.mul d)).congr_deriv;ring
  exact (he _ _ _ _ ha.fst hb.fst).prodMk (he _ _ _ _ ha.snd hb.snd)
theorem vel_diff {P:ℝ→Base} {E:Base} (h:HasDerivAt P E t) (x:Plane):
    HasDerivAt (fun t=>vel (P t).W x) (Cut.changeAt E x) t:=by
  have ha:HasDerivAt (fun t=>(P t).a) E.a t:=h.fst.fst.fst
  have hb:HasDerivAt (fun t=>(P t).b) E.b t:=h.fst.fst.snd
  have hh:HasDerivAt (fun t=>(P t).h) E.h t:=h.fst.snd.fst
  have hd:HasDerivAt (fun t=>(P t).d) E.d t:=h.fst.snd.snd
  let u:=x.1*x.2
  let w:=x.2^2
  have h₁:=(((ha.const_sub 1).mul_const u).sub_const x.2).add ((hh.sub hd).mul_const w)
  have h₂:=((hd.mul_const u).const_add (x.1-x.1^2)).sub (hb.mul_const w)
  apply ((h₁.prodMk h₂).congr_of_eventuallyEq ?_).congr_deriv
  · ext <;>simp [Cut.changeAt,vel,hom,Base.W,Base.a,Base.b,Base.h,Base.d,SecWeak.S,u,w] <;>ring
  filter_upwards [] with t
  ext <;>simp [vel,hom,Base.W,SecWeak.S,u,w] <;>ring
namespace Params
theorem change_F {p:ℝ→Params} {a b c:ℝ}
    (ha:HasDerivAt (fun t=>(p t).det0) a t)
    (hb:HasDerivAt (fun t=>(p t).M) b t) (hc:HasDerivAt (fun t=>(p t).N) c t)
    (h:HasDerivAt x v t):
    HasDerivAt (fun t=>(p t).F (x t)) ((p t).lin (x t) v+
      (0,a*(x t).1-b*(x t).1^2-c*(x t).1*(x t).2)) t:=by
  have hx:HasDerivAt (fun t=>(x t).1) v.1 t:=h.fst
  have hy:HasDerivAt (fun t=>(x t).2) v.2 t:=h.snd
  have hu:=hx.neg.sub ((hx.const_add 1).mul hy)
  have hv:=((((((ha.const_add 1).mul hx).add hy).sub (hb.mul (hx.pow 2))).sub
    ((hc.mul hx).mul hy)).sub (hy.pow 2))
  apply (hu.prodMk hv).congr_deriv
  ext <;>simp [lin,leadD] <;>ring
theorem diff_F (p:Params) (h:HasDerivAt x v t):
    HasDerivAt (fun t=>p.F (x t)) (p.lin (x t) v) t:=by
  simpa only [zero_mul,sub_zero,Prod.mk_zero_zero,add_zero] using
    (change_F (p:=fun _=>p) (hasDerivAt_const ..) (hasDerivAt_const ..) (hasDerivAt_const ..) h)
end Params
end Chambers.Sct.Hold.Wall