import CoveFlow261

/-! Descending r along the affine pressure always continues
    a two-orbit label, even at a simultaneous saddle loop. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open Fade (tower axis is_tower Domain)
variable {f:Coeff} {b:Plane} {P:ℝ→Plane} {x y:ℝ}

def down (b:Plane) (t:ℝ):=step b (-t)
@[simp] theorem down_begin (b:Plane):down b 0=b:=by simp [down]
theorem down_r (b:Plane) (t:ℝ):(down b t).1=b.1-t:=by simp [down,step,dir,sub_eq_add_neg]
theorem down_reg (b:Plane):AnalyticAt ℝ (down b) 0:=by
  apply ContDiffAt.analyticAt;unfold down step;fun_prop
theorem down_current (h:Chart b):Current b (down b):=by
  refine ⟨h,down_begin _,down_reg _,?_⟩
  by_cases hi:circuit (F (map b))
  swap;exact .inl hi
  obtain ⟨_,_,c,p,_⟩:=Route.remove h.proper.1 h.proper.well h.proper.general hi
  have hg:=p.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h.1.walk_deriv (begin_walk _).symm
  have hd:=hg.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).fun_neg) (by simp)
  right;refine ⟨c,p,?_⟩
  change deriv ((p.gap ∘ walk b) ∘ (fun t:ℝ=>-t)) 0<0
  rw [hd.deriv]
  exact mul_neg_of_pos_of_neg (pressure p h) (by norm_num)
open ChamberAffineAct (Kr)
def room (b:Plane):=K b-edge b.1
def inward (r:ℝ):=2/(1-2*r)^2-Kr r (edge r)
def rise (b:Plane):=ChamberAffineAct.c b.1*room b+inward b.1
theorem Chart.room (h:Chart b):0<room b:=sub_pos.mpr h.2
theorem moves (h:Chart b):HasDerivAt (room ∘ down b) (rise b) 0:=by
  have hk:=h.1.k_deriv.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).neg) (by simp)
  have he:HasDerivAt (fun t:ℝ=>edge (down b t).1) (-(2/(1-2*b.1)^2)) 0:=by
    simp_rw [down_r,edge]
    have hz:=h.1.den.ne'
    refine ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div ((((hasDerivAt_id' (0:ℝ)).const_sub b.1).const_mul 2).const_sub 1)
      (by simpa using hz)).congr_deriv ?_
    simp only [sub_zero];ring
  refine (hk.fun_sub he).congr_deriv ?_
  unfold rise room target inward Kr
  ring
theorem inward_pos (hx:x∈Ioo 0 (1/5)):0 < inward x:=sub_pos.mpr (ChamberAffineAct.inward ⟨hx.1,hx.2⟩)
theorem control (hx:x∈Ioo 0 (1/5)):ContinuousAt ChamberAffineAct.c x ∧ ContinuousAt inward x:=by
  have h₁:=hx.1
  have h₂:0<1-2*x:=by linarith only [hx.2]
  have h₃:0<ChamberAffineSmall.H x 1:=ChamberAffineSmall.height_pos h₁
  have ht:ContinuousAt (fun r:ℝ=>ChamberAffineSmall.H r 1) x:=by
    unfold ChamberAffineSmall.H;fun_prop (disch:=positivity)
  have hc:ContinuousAt ChamberAffineAct.c x:=by
    unfold ChamberAffineAct.c ChamberAffineAct.Hr ChamberAffineAct.s₀
    fun_prop (disch:=positivity)
  refine ⟨hc,?_⟩
  unfold inward edge Kr ChamberHermite.D ChamberAffineAct.s₀
  fun_prop (disch:=positivity)
theorem bound {r R:ℝ} (h:0<r) (h':R<1/5):∃ L:ℝ,∀ b:Plane,b.1∈Icc r R → Chart b →
    -L*room b<rise b ∧ rise b<L*(1+room b):=by
  have ht:ContinuousOn (fun t:ℝ=>max |ChamberAffineAct.c t| (inward t)) (Icc r R):=by
    intro t ht
    obtain ⟨hc,hi⟩:=control ⟨h.trans_le ht.1,ht.2.trans_lt h'⟩
    exact (hc.abs.max hi).mono_left nhdsWithin_le_nhds
  obtain ⟨M,hM⟩:=(isCompact_Icc.image_of_continuousOn ht).bddAbove
  refine ⟨M+1,fun b hr hb=>?_⟩
  have hi:=lt_of_le_of_lt (hM (mem_image_of_mem _ hr)) (lt_add_one M)
  obtain ⟨hc,hv⟩:=max_lt_iff.mp hi
  have hh:=inward_pos hb.1.1
  obtain ⟨hl,hu⟩:=abs_lt.mp hc
  unfold rise
  constructor <;>linarith only [hh,hv,mul_lt_mul_of_pos_right hl hb.room,mul_lt_mul_of_pos_right hu hb.room]

end Chambers.Sct.Jump.Shoal.Cove
