import SkiesJetDepth261
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
variable {p m:ℝ} {x:Patch} {f:ℝ→Patch}
theorem Base.lam_pos (h:Base p x):0<lam p x:=div_pos h.table.Hpos h.table.Vpos
theorem Base.box_pos (h:Base p x):0<box p x:=
  div_pos (mul_pos (mul_pos (h.table.big.trans h.outer) h.table.big) h.side) (sq_pos_of_pos (h.table.big.trans_le h.time))
theorem Base.time_pos (h:Base p x):0<Patch.time p x:=by
  have ht:p/(p+2)<1:=by apply (div_lt_one (by linarith only [h.power])).mpr;linarith
  exact mul_pos (sub_pos.mpr (ht.trans (h.gap.trans_le h.time))) h.lam_pos
theorem Terrain.size_pos (h:Terrain p x):0<size p x:=
  mul_pos (div_pos h.toBase.table.Vpos (pow_pos h.toBase.table.Hpos 4)) (sq_pos_of_neg h.merit)
theorem scaled_rate (P:Table) (ht:P.h<P.A) :
    (P.deltaV*P.H^4-P.V*(4*P.H^3*P.hdot))/(P.H^4)^2*P.L^2+
       (P.V/P.H^4)*(2*P.L*P.Ldot)= -P.L*P.full.j 1/P.H^4:=by
  have he:=P.normalized ht
  have hi:=P.inner
  unfold Table.hdot
  field_simp [P.Hpos.ne'] at he ⊢
  linear_combination P.L*he+P.L^2*hi
namespace Moves
variable {hx:Base p x} (hf:Moves hx m f)
include hf
theorem box':HasDerivAt (box p ∘ f) 0 0:=by
  have he:(h p (f 0))^2≠0:=by rw [hf.val];exact pow_ne_zero _ (hx.table.big.trans_le hx.time).ne'
  apply (hf.U'.div (hf.h'.pow 2) he).congr_deriv
  simp only [comp_apply,Pi.pow_apply,hf.val]
  have hu:U x= -hx.table.pi 0:=by unfold U Table.pi Table.G Base.table;ring
  rw [hu,show h p x=hx.table.h from rfl]
  apply div_eq_zero_iff.mpr;left
  linear_combination -m*hx.table.h*hx.table.outer hx.wobbles.2
theorem time':HasDerivAt (time p ∘ f) (-m*p*(p+1)*lam p x) 0:=by
  apply ((hf.h'.sub_const (p/(p+2))).mul hf.lam').congr_deriv
  simp only [comp_apply,hf.val]
  rw [Table.hdot,Table.Bump,Table.tau]
  change m*((2+p)*hx.table.eta*(h p x-1)+(2*hx.table.eta-p*(p+1)))*lam p x+
    (h p x-p/(p+2))*(-m*((2+p)*hx.table.eta)*lam p x)=_
  have:=hx.power;field_simp;ring
theorem size':HasDerivAt (size p ∘ f) (-m*L p x*hx.table.full.j 1/(h p x-1)^4) 0:=by
  have he:(h p (f 0)-1)^4≠0:=by rw [hf.val];exact pow_ne_zero _ hx.table.Hpos.ne'
  apply ((hf.V'.div ((hf.h'.sub_const 1).pow 4) he).mul (hf.L'.pow 2)).congr_deriv
  simp only [comp_apply,Pi.pow_apply,Pi.div_apply,hf.val]
  rw [show h p x-1=hx.table.H from rfl,show V x=hx.table.V from rfl,show L p x=hx.table.L from rfl]
  linear_combination m*scaled_rate hx.table hx.wobbles.2
end Moves

theorem Base.depth_pos (hx:Base p x):0<depth p x:=by
  apply mul_pos (sq_pos_of_pos hx.lam_pos)
  apply sub_pos.mpr
  apply (fixed hx.power).gain zero_lt_one hx.gap
  intro y hy
  rw [potential,expansion]
  have ht:=zero_lt_one.trans hy.1
  refine mul_pos (div_pos (Real.rpow_pos_of_pos ht _) ht) (mul_pos ?_ (add_pos ht hx.side))
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hy.1) (sub_neg.mpr (hy.2.trans hx.outer)))
    (sub_neg.mpr hy.2)
end Chambers.Skies.Median.Jet.Patch