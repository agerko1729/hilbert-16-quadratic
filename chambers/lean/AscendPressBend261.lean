import AscendPressWeight261
import AscendPullFence261

/-! Infinitesimal bending of the graph absorbs an
arbitrarily weak loss in slope when there is a
strict gain in the horizontal constant. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open Ascend (Base LargerSide)
open Pull (Rm QV RV shift)
variable {p : Params} (u : Flight p) {y : ℝ}

theorem allowance {b : ℝ} (hb : 0<b) :
    ∃ c d, 0<d ∧ ∀ v∈u.swept, d≤b*(1-v.1)+c*bendK p 0 v := by
  let f := fun z : ℝ × Base => b*(1-z.2.1)+z.1*bendK p 0 z.2
  have hc : Continuous f := by unfold f bendK;fun_prop
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v∈u.swept,v∈u.swept → 0<t → 0<f (t,v) := by
    apply u.swept_compact.eventually_forall_of_forall_eventually
    intro v hv
    rcases (u.swept_mem hv).2.lt_or_eq with hl|he
    · have hh : 0<f (0,v) := by simp [f,mul_pos hb (sub_pos.mpr hl)]
      exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds hh)).mono (fun _ h _ _ => h)
    have hk : 0<bendK p 0 v := by
      obtain ⟨hs,_,hl,_⟩ := u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg
      simp [bendK,he,u.swept_high hv he]
      linarith only [hs,hl]
    have hg : Continuous (fun z : ℝ × Base => bendK p 0 z.2) := by unfold bendK;fun_prop
    filter_upwards [hg.continuousAt.eventually_mem (Ioi_mem_nhds hk)] with z hz hv ht
    exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le (sub_nonneg.mpr (u.swept_mem hv).2)) (mul_pos ht hz)
  obtain ⟨c,hc',hv⟩ := (eventually_mem_nhdsWithin.and
    (h.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  have hm : Continuous (fun v => f (c,v)) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v,hv',hl⟩ := u.swept_compact.exists_isMinOn ⟨_,u.sheet_mem zero_lt_one⟩ hm.continuousOn
  exact ⟨c,f (c,v),hv _ hv' hv' hc',fun _ h => hl h⟩

def drift (p : Params) (b d : ℝ) : Base := ((V p).1,(V p).2.1-d,(V p).2.2+b)
def leaning (c y : ℝ) := shape p (u.tangent y) y+c/(1+y)
def rocking (c y : ℝ) := tilt p (u.tangent y) (u.ratioTerm y) y-c*y/(1+y)^2

theorem change_D (h : LargerSide p) (ht : p.R p.A=0) (hy : 0<y) (c : ℝ) :
    HasDerivAt (leaning u c) (rocking u c y/y) y := by
  have hd := (hasDerivAt_const y c).fun_div ((hasDerivAt_id' y).const_add 1) (by positivity)
  apply ((move_D u h ht hy).fun_add hd).congr_deriv
  unfold rocking;field_simp;ring

theorem change_bound (c : ℝ) : ∃ B, ∀ y,0<y →
    |(1+y)*leaning u c y|≤B ∧ |(1+y)*rocking u c y|≤B := by
  obtain ⟨B,_,hB⟩ := bound u
  refine ⟨B+|c|,fun y hy => ?_⟩
  have h₁ : (1+y)*leaning u c y=(1+y)*shape p (u.tangent y) y+c := by unfold leaning;field_simp
  have h₂ : (1+y)*rocking u c y=(1+y)*tilt p (u.tangent y) (u.ratioTerm y) y-c*Flight.wing y := by
    unfold rocking Flight.wing;field_simp
  rw [h₁,h₂]
  refine ⟨(abs_add_le _ _).trans (add_le_add_left (hB y hy).1 _), (abs_sub _ _).trans (add_le_add (hB y hy).2 ?_)⟩
  rw [abs_mul,abs_of_pos (Flight.wing_range hy).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (Flight.wing_range hy).2.le

theorem change_rate (c b d : ℝ) (hy : 0<y) :
    let m := u.tangent y
    let n := u.ratioTerm y
    RV p (drift p b d) m y +leaning u c y*(Rm p m y-n*y^2)-n*QV p (drift p b d) y-
      rocking u c y*Flight.run p m y =
      b-d*y+(1+y)*c*bendK p 0 (u.sheet y) := by
  let m := u.tangent y
  let n := u.ratioTerm y
  have hh : tilt p m n y*Flight.run p m y=RV p (V p) m y+shape p m y*(Rm p m y-n*y^2)-n*QV p (V p) y :=
    div_mul_cancel₀ _ (u.run_pos hy).ne'
  dsimp only
  unfold rocking leaning drift
  rw [sub_mul,hh]
  simp only [RV,QV,Rm,bendK,Flight.sheet,Flight.run,Flight.wing,m,n]
  field_simp;ring

end Chambers.Bautin.Sky.Press