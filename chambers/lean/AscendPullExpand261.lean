import AscendPullPoly261
import AscendPullBound261

/-! Exact quadratic remainder for a simultaneous change
of coefficients and graph. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Pull
open FourCycles (Params)
open Ascend (Base LargerSide)

def shift (r : Params) (v : Base) (c : ℝ) : Params :=
  ⟨r.q,r.C,r.A+c*v.1,r.e+c*v.2.1,r.j+c*v.2.2⟩
def recoil (r : Params) (v : Base) (b d y : ℝ) :=
  let a := v.1
  let h := r.t*a
  (-r.k)*b^2*y^2+(-a+(2*r.q-1)*h)*b*y-a*h+r.q*h^2-b*h-2*r.q*b*h/(1+r.q)-
  d*(b*y^2+QV r v y)
def rem (r : Params) (v : Base) (z : Base) :=
  let x := z.1
  let b := z.2.1
  let d := z.2.2
  let a := v.1
  let h := r.t*a
  (-r.k)*b^2*x^2+(-a+(2*r.q-1)*h)*b*x-a*h+r.q*h^2-b*h*(1-x)-2*r.q*b*h*(1-x)/(1+r.q)-
  d*(b*x^2+h*(1-(1-x)/(1+r.q)))

theorem expand (r : Params) (v : Base) (m n b d c y : ℝ) :
    res (shift r v c) (m+c*b) y - (n+c*d)*Flight.run (shift r v c) (m+c*b) y =
      res r m y - n*Flight.run r m y +
      c*(RV r v m y+b*(Rm r m y-n*y^2)-n*QV r v y-d*Flight.run r m y) +
      c^2*recoil r v b d y := by
  simp only [res,Flight.run,RV,Rm,QV,recoil,off,dip,g,Params.k,Params.t,shift,div_eq_mul_inv]
  ring

theorem remainder (r : Params) (v : Base) (B : ℝ) :
    ∃ M, 0<M ∧ ∀ b d y, 0<y → |(1+y)*b|≤B → |(1+y)*d|≤B → -M≤recoil r v b d y := by
  have hc : Continuous (rem r v) := by unfold rem;fun_prop
  let S := Icc (0:ℝ) 1 ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M,hM⟩ := (hs.image hc).bddBelow
  refine ⟨|M|+1,by positivity,fun b d y hy hb hd => ?_⟩
  let z := (Flight.wing y,(1+y)*b,(1+y)*d)
  have hz : z∈S := ⟨Ioo_subset_Icc_self (Flight.wing_range hy),abs_le.mp hb,abs_le.mp hd⟩
  have he : rem r v z=recoil r v b d y := by
    simp only [rem,z,Flight.wing,recoil,QV,div_eq_mul_inv]
    generalize h : (1+r.q)⁻¹=t
    field_simp;ring
  exact (by linarith only [neg_abs_le M] : -(|M|+1)≤M) |>.trans
    ((hM (mem_image_of_mem _ hz)).trans_eq he)

theorem outruns {r t : Params} (hq : t.q=r.q) (hC : t.C=r.C) (hA : t.A=r.A) (he : r.e≤t.e)
    {b : ℝ} (hj : r.j+b<t.j) {m n y : ℝ} (hy : 0<y) :
    res r m y-n*Flight.run r m y+b < res t m y-n*Flight.run t m y := by
  unfold res Flight.run off dip g Params.k
  rw [hq,hC,hA]
  linarith only [hj,mul_le_mul_of_nonneg_right he hy.le]

end Chambers.Bautin.Sky.Pull