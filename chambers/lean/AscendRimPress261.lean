import AscendPressWeight261
import AscendValeRates261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open FourCycles.Variation (lam b₀ κ)
open Ascend (Base)
open Pull (Rm Ry RV QV Qy Q_D R_D)
variable {p : Params} (u : Flight p) {y : ℝ}


def levy (p : Params) (m y : ℝ) := κ p*y*(1+y)/Flight.run p m y

theorem kappa (h : p.saddleRange) : κ p=lam p-p.C*p.A-p.e := by
  unfold κ
  rw [Ascend.height_eq h]
  unfold Ascend.height Ascend.base Ascend.ceiling lam
  have := h.1
  field_simp;ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem full_identity (h : p.saddleRange) (hq : 0<p.q) (m y : ℝ) :
    (RV p (V p) m y-y*Hy p m y)*Flight.run p m y +
    H p m y*(Rm p m y+y*Qy p m y) -
    res p m y*(QV p (V p) y+Hm p m y)=κ p*y*(1+y) := by
  have ha := h.1
  unfold V RV QV H Hm Hy K G factor Ry Rm Qy
  simp only [kappa h,b₀,lam,Params.direction,Flight.run,res,railA,railB,off,dip,g,Params.t,Params.k]
  field_simp
  ring

def rock (p : Params) (m n y : ℝ) := tilt p m n y-levy p m y/Flight.run p m y

theorem rim_D (hp : p.saddleRange) (hy : 0<y) :
    HasDerivAt (fun y => shape p (u.tangent y) y)
      (rock p (u.tangent y) (u.ratioTerm y) y / y) y := by
  have hf := u.tangent_rate hy
  have hh := (H_D (p:=p) hf hy).fun_div (Q_D hf p) (u.run_pos hy).ne'
  apply hh.congr_deriv
  let m := u.tangent y
  have he := full_identity hp u.good.positive m y
  have hr := u.run_pos hy
  unfold rock tilt levy shape Flight.ratioTerm
  unfold m at he
  field_simp
  linear_combination -(Flight.run p (u.tangent y) y)*he

theorem rim_bound : ∃ B,∀ y,0<y →
    |(1+y)*shape p (u.tangent y) y|≤B ∧ |(1+y)*rock p (u.tangent y) (u.ratioTerm y) y|≤B := by
  let f := fun z : Base=> |κ p*z.1*(1-z.1)/(Flight.rateQ p z)^2|
  have hc : ContinuousOn f u.swept := by
    intro z hz
    have h₀ := u.rate_pos hz
    have ht : ContinuousAt (Flight.rateQ p) z := by unfold Flight.rateQ;fun_prop
    apply ContinuousAt.continuousWithinAt
    unfold f;fun_prop (disch:=positivity)
  obtain ⟨C,hC⟩ := (u.swept_compact.image_of_continuousOn hc).bddAbove
  obtain ⟨B,_,hB⟩ := bound u
  refine ⟨B+|C|,fun y hy => ⟨(hB y hy).1.trans (le_add_of_nonneg_right (abs_nonneg _)),?_⟩⟩
  have he : |(1+y)*(levy p (u.tangent y) y/Flight.run p (u.tangent y) y)|=f (u.sheet y) := by
    unfold f
    rw [u.rate_eq hy]
    apply congrArg abs
    unfold levy Flight.sheet Flight.wing
    have := u.run_pos hy
    field_simp;ring
  unfold rock;rw [mul_sub]
  exact (abs_sub _ _).trans (add_le_add (hB y hy).2 (he.le.trans ((hC (mem_image_of_mem _ (u.sheet_mem hy))).trans (le_abs_self _))))

end Chambers.Bautin.Sky.Press
