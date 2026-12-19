import SkiesJetPatch261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
open Chambers.Affine Wheel
variable {p m:ℝ} {x:Patch} {f:ℝ→Patch} {g:ℝ→Plane} {v:Plane}
structure Moves (hx:Base p x) (m:ℝ) (f:ℝ→Patch):Prop where
  val:f 0=x
  go:HasDerivAt f (m • hx.table.drive) 0
namespace Moves
variable {hx:Base p x} (hf:Moves hx m f)
include hf
theorem dA:HasDerivAt (fun t=>(f t).1) (m*hx.table.da) 0:=hf.go.fst
theorem dB:HasDerivAt (fun t=>(f t).2.1) (m*hx.table.db) 0:=hf.go.snd.fst
theorem dc:HasDerivAt (fun t=>(f t).2.2) (m*hx.table.dc) 0:=hf.go.snd.snd
theorem V':HasDerivAt (V ∘ f) (m*hx.table.deltaV) 0:=by
  apply (((hf.dA.sub_const 1).mul (hf.dB.sub_const 1)).mul (hf.dc.add_const 1)).congr_deriv
  dsimp only [Pi.mul_apply];rw [hf.val,←hx.table.changes.1];unfold Table.a Table.b Table.c Base.table;ring
theorem S':HasDerivAt (S ∘ f) (m*hx.table.deltaS) 0:=by
  have ha:=hf.dA.sub_const 1
  have hb:=hf.dB.sub_const 1
  apply ((ha.mul hb).sub ((ha.add hb).mul (hf.dc.add_const 1))).congr_deriv
  dsimp only [Pi.add_apply];rw [hf.val,←hx.table.changes.2.1];unfold Table.a Table.b Table.c Base.table;ring
theorem U':HasDerivAt (U ∘ f) (-m*hx.table.pdot 0) 0:=by
  apply ((hf.dA.mul hf.dB).mul hf.dc).congr_deriv
  dsimp only [Pi.mul_apply];rw [hf.val,Table.pdot,Table.gdot,←hx.table.changes.1,←hx.table.changes.2.1,←hx.table.changes.2.2]
  unfold Table.a Table.b Table.c Base.table;ring
theorem h':HasDerivAt ((h p) ∘ f) (m*hx.table.hdot) 0:=by
  have hd:=((((hf.dA.add hf.dB).sub hf.dc).sub_const 1).const_mul (1+p)).sub_const 1
  apply (hd.div_const (2*p+3)).congr_deriv
  apply (div_eq_iff (show 2*p+3≠0 from hx.table.rpos.ne')).mpr
  have he:=hx.table.aligned hx.aligned
  rw [←hx.table.changes.2.2] at he
  change (1+p)*_+(3+2*p)*_=0 at he
  linear_combination -m*he
theorem L':HasDerivAt ((L p) ∘ f) (m*hx.table.Ldot) 0:=by
  have he:(V ∘ f) 0≠0:=by rw [comp_apply,hf.val];exact hx.table.Vpos.ne'
  apply ((((hf.h'.sub_const 1).neg).mul ((hf.S'.div hf.V' he).add_const p)).sub_const 1).congr_deriv
  dsimp only [comp_apply,Pi.div_apply,Pi.neg_apply];rw [hf.val]
  unfold Table.Ldot
  change _=m*(-hx.table.hdot*(S x/V x+p)-(h p x-1)*(hx.table.deltaS*V x-S x*hx.table.deltaV)/(V x)^2)
  ring
theorem z':HasDerivAt (z ∘ f) (m*hx.table.db/x.2.1^2) 0:=by
  have he:(f 0).2.1≠0:=by rw [hf.val];exact hx.table.big.ne'
  apply ((hf.dB.sub_const 1).div hf.dB he).congr_deriv
  rw [hf.val];ring
end Moves

def G (p:ℝ) (x:Patch):=raw (p+1) ((2*p+3)*h p x) ((p+1)*V x) ((p+1)*U x)
theorem g_eq (hx:Base p x):G p x=hx.table.rawF:=by
  unfold G Table.rawF
  rw [show hx.table.k*hx.table.A*hx.table.B*hx.table.v=(p+1)*U x by unfold Table.k U Base.table;ring];rfl
theorem Moves.change {hx:Base p x} (hf:Moves hx (-1) f) (hv:HasDerivAt g v 0):
    HasDerivAt (fun t=>G p (f t) (g t)) (hx.table.rawC (g 0)+hx.table.rawD (g 0) v) 0:=by
  have ha:HasDerivAt (fun t=>(g t).1) v.1 0:=hv.fst
  have hb:HasDerivAt (fun t=>(g t).2) v.2 0:=hv.snd
  have hi:=(ha.sub (((hf.V'.const_mul (p+1)).add_const 1).mul hb)).add ((ha.pow 2).const_mul (p+1))
  have hj:=hi.sub (((hf.h'.const_mul (2*p+3)).mul ha).mul hb)
  refine ((hj.sub ((hf.U'.const_mul (p+1)).mul (hb.pow 2))).prodMk ((ha.sub hb).add (ha.mul hb))).congr_deriv ?_
  unfold Table.rawC Table.rawD
  simp only [comp_apply,hf.val,Pi.mul_apply,Pi.pow_apply]
  change _= ((p+1)*hx.table.deltaV*(g 0).2+(2*p+3)*hx.table.hdot*(g 0).1*(g 0).2-(p+1)*hx.table.pdot 0*(g 0).2^2,0)+
    ((1+2*(p+1)*(g 0).1-(2*p+3)*h p x*(g 0).2)*v.1-
      ((p+1)*V x+1+(2*p+3)*h p x*(g 0).1+2*(p+1)*x.1*x.2.1*x.2.2*(g 0).2)*v.2,_)
  unfold U;ext <;> dsimp <;> ring
end Chambers.Skies.Median.Jet.Patch