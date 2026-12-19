import CorkMove261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
open Twin.Pair (Absent)
variable {a:Sheet} {r d e:ℝ}
def gate (a:Sheet) (r:ℝ) (p:Plane):=p.1+(height a-n a)/(m a-a.u)-(r-m a)/(m a-a.u)*p.2
theorem mult (h:a.Side) (r:ℝ) (p:Plane):
    (m a-a.u)*gate a r p=bar a (carry a r p)-n a:=by
  rw [lined];unfold gate;field_simp [(sub_pos.mpr (bound h).1).ne'];ring
def rails (h:a.Side) (hr:a.u<r) (hn:r≠m a) (d e:ℝ):Rail (rear a r d e) where
  m:=(r-m a)/(m a-a.u)
  b:=(height a-n a)/(m a-a.u)
  c:=a.q*(m a-a.u)
  skew:=div_ne_zero (sub_ne_zero.mpr hn) (sub_pos.mpr (bound h).1).ne'
  width:=div_pos (limit h) (sub_pos.mpr (bound h).1)
  scale:=mul_pos h.good.1.1 (sub_pos.mpr (bound h).1)
  field:=by
    intro p;change _= -_*p.2*gate a r p
    rw [motion h hr,←mult h];ring
  knots:=by
    intro p hz hd
    have he:=motion h hr d e p
    rw [hz,Prod.fst_zero,←mult h] at he
    have hk:p.2≠0:=fun hv=>hd.not_ge (guard_axis h hr d e hz hv)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr h.good.1.1.ne') hk))).resolve_left (sub_pos.mpr (bound h).1).ne'
def path (h:a.Side) (hr:a.u<r) (hn:r≠m a) (he:0≤e) (hs:0<d+e*n a):Inlet.Bowing.Lifts (rear a r 0 0) (rear a r d e) where
  rail:=rails h hr hn d e
  fall:=fun p=>(r-a.u)*(d+e*bar a (carry a r p))
  good:=fun _=>guard_axis h hr d e
  positive:=by
    intro p hp
    have hv:=mul_nonneg (sub_nonneg.mpr (bound h).1.le) (show 0≤gate a r p from hp)
    rw [mult h] at hv
    exact mul_pos (sub_pos.mpr hr) (by linarith only [hs,mul_nonneg he hv])
  shift:=by
    intro p;apply Prod.ext
    · simp only [Prod.fst_add,add_zero,motion h hr]
    simp only [Prod.snd_add,vertical hr,motion h hr,terms,carried h]
    ring
theorem absent_pull {D:Matrix2} {v:Plane} (M:Pushes D v f g) (h:Absent g (act D p+v)):Absent f p:=by
  refine ⟨fun hz=>Safe.pull M (h.safe ?_),fun hz=>h.none (hz.push M)⟩
  rw [Node.Focus,trace_jac,determinant_jac] at hz ⊢
  rwa [(M.eigenvalues _).1,(M.eigenvalues _).2]
theorem lifted {D:Matrix2} {v:Plane} (M:Pushes D v f g) (hf:(zeros g).Finite):(zeros f).Finite:=by
  let T:=fun p:Plane=>act D p+v
  have hi:Injective T:=fun _ _ he=>inj M (add_right_cancel he)
  apply (hf.preimage hi.injOn).subset
  intro p hp
  change vel g (act D p+v)=0
  rw [M.forward,hp,act_zero]
theorem value (h:a.Side) (hr:a.u<r) (he:0≤e) (hs:0<d+e*n a): tr (seek a r 0 0) (loc a)<tr (seek a r d e) (loc a):=by
  rw [freq a r d e _ (chord h)]
  apply lt_add_of_pos_right
  exact mul_pos (sub_pos.mpr hr) (by change 0<d+e*height a;linarith only [hs,mul_nonneg he (limit h).le])
theorem stretches (h:a.Side) (hr:a.u<r) (hn:r≠m a) (he:0≤e) (hs:0<d+e*n a)
    (ht:0<tr (seek a r 0 0) (loc a)) (hf:¬Tests.At (seek a r 0 0) (loc a))
    (hg:(zeros (seek a r d e)).Finite) (hk:(zeros (seek a r 0 0)).Finite):Absent (seek a r d e) (loc a):=by
  have hh:0<tr (rear a r d e) 0:=by rw [(diagonal hr _ _).1];exact ht.trans (value h hr he hs)
  have hd (u v:ℝ):0<det (rear a r u v) 0:=by rw [(diagonal hr _ _).2];exact live _ _ _ h
  have hv:¬Tests.At (rear a r 0 0) 0:=fun hq=>hf (by simpa only [act_zero,zero_add] using hq.push (push hr _ _))
  have ha:Absent (rear a r d e) 0:=(path h hr hn he hs).bare hh (centerR h hr _ _) (hd 0 0)
    ((diagonal hr 0 0).1.symm ▸ ht) (hd _ _) (lifted (push hr _ _) hg) (lifted (push hr _ _) hk) (opposite h hr _ _) hv
  apply absent_pull (push hr _ _).inverse;simpa using ha
end Sheet.Bowing
end Chambers.Sct.Inlet
