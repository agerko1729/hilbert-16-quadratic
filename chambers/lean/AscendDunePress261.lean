import AscendDuneThreshold261
import AscendPressFence261
import AscendPressRoof261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open FourCycles.Variation (lam b₀)
open Ascend (Base LargerSide)
open Ascend.Dune (Sun)
open Pull (Rm Ry RV QV Qy Q_D R_D)
variable {p:Params} (u:Flight p) {y:ℝ}
theorem sun_identity (h : Sun p) (ht : p.R p.A=0) (m : ℝ) {y : ℝ} (_hy : 0<y) :
    (RV p (V p) m y-y*Hy p m y)*Flight.run p m y +
    H p m y*(Rm p m y+y*Qy p m y) -
    res p m y*(QV p (V p) y+Hm p m y)=0 := by
  have ha := h.pos
  have hq := h.left
  unfold V RV QV H Hm Hy K G factor Ry Rm Qy
  have hj : p.j=Ascend.ceiling p p.A p.e := sub_eq_zero.mp ((Ascend.height_eq h.range).symm.trans ht)
  simp only [b₀,lam,Params.direction,Flight.run,res,railA,railB,off,dip,g,Params.t,Params.k,hj,Ascend.ceiling,Params.t]
  field_simp
  ring

theorem sun_move (hp : Sun p) (ht : p.R p.A=0) (hy : 0<y) :
    HasDerivAt (fun y => shape p (u.tangent y) y)
      (tilt p (u.tangent y) (u.ratioTerm y) y / y) y := by
  have hf := u.tangent_rate hy
  have hh := (H_D (p:=p) hf hy).fun_div (Q_D hf p) (u.run_pos hy).ne'
  apply hh.congr_deriv
  let m := u.tangent y
  have he := sun_identity hp ht m hy
  have hr := u.run_pos hy
  unfold tilt shape Flight.ratioTerm
  unfold m at he
  field_simp
  linear_combination -(Flight.run p (u.tangent y) y)*he

theorem sun_rate (h : Sun p) (ht : p.R p.A=0) (hy : 0<y) (c : ℝ) :
    HasDerivAt (leaning u c) (rocking u c y/y) y := by
  have hd := (hasDerivAt_const y c).fun_div ((hasDerivAt_id' y).const_add 1) (by positivity)
  apply ((sun_move u h ht hy).fun_add hd).congr_deriv
  unfold rocking;field_simp;ring

end Chambers.Bautin.Sky.Press
