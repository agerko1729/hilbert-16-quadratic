import RichAxis261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich.Axis.Point
open Chambers.Affine
variable (q:Point) {u:ℝ→Plane} {t s:ℝ}
def rise (p:Plane):=Real.exp (q.A p)*q.k^2*(q.z p)^2*((p.2-1)*(q.k*q.force p.2-q.B))
theorem strict {p:Plane} (hy:0<p.2) (hn:p.1≠0) (he:p.2≠1) : 0<q.rise p :=
  mul_pos (mul_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos q.kpos))
    (sq_pos_of_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hy _).ne' hn))) (q.sign hy he)
theorem weak {p:Plane} (hy:0<p.2) : 0≤q.rise p := by
  rcases eq_or_ne p.1 0 with e|e
  · simp [rise,z,e]
  rcases eq_or_ne p.2 1 with h|h
  · simp [rise,h]
  exact (q.strict hy e h).le
theorem change (hd:HasDerivAt u (s • vel q.f (u t)) t) (hu:0<(u t).2) :
    HasDerivAt (fun t=>q.energy (u t)) (s*q.rise (u t)) t := by
  rw [q.rate] at hd
  let v:=(u t).1
  let y:=(u t).2
  have hv:HasDerivAt (fun r=>(u r).1) (s*q.law (u t)) t:=hd.fst
  have hy:HasDerivAt (fun r=>(u r).2) (s*(v*y)) t:=hd.snd
  have hw:HasDerivAt (fun r=>(u r).2^q.p) (s*v*q.p*y^q.p) t:=by
    apply ((Real.hasDerivAt_rpow_const (p:=q.p) (.inl hu.ne')).comp t hy).congr_deriv
    rw [Real.rpow_sub_one hu.ne'];unfold y;field_simp
  have hz:HasDerivAt (fun r=>q.z (u r)) (s*(y-1)*(q.B*q.z (u t)-q.force y)) t:=by
    apply (hw.mul hv).congr_deriv
    unfold v y law z force;ring
  have hT:HasDerivAt (fun r=>q.T (u r).2) (s*v*(y^q.p)^2*(y-1)*(y-q.o)) t:=by
    apply ((hw.pow 2).mul (((hy.const_mul q.b).const_add q.a).add ((hy.pow 2).const_mul q.c))).congr_deriv
    obtain ⟨ha,hb,hc⟩:=q.rules
    dsimp only [Pi.add_apply,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,y] at *
    linear_combination s*v*((u t).2^q.p)^2*(ha+(u t).2*hb+(u t).2^2*hc)
  have he:HasDerivAt (fun r=>q.A (u r))
      (q.k*(s*(y-1)*(q.B*q.z (u t)-q.force y))-q.k^2*s*(y-1)*q.z (u t)*q.force y) t:=by
    apply ((hz.const_mul q.k).add (hT.const_mul (q.k^2*q.C))).congr_deriv
    unfold v y z force;ring
  apply ((((hz.const_mul q.k).const_sub 1).mul he.exp).sub_const 1).congr_deriv
  unfold rise y;ring
end Chambers.Sct.Rich.Axis.Point