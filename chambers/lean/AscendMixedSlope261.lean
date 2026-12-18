import BautinTravelSlope261
import BautinEnds261

/-! Bounded cofactor and its forced limits on the rising
west-to-north saddle separatrix. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {y : ℝ}

def run (p : Params) (m y : ℝ) := m*y^2+off p*y+(g p-dip p)
def ratioTerm (y : ℝ) := res p (u.tangent y) y/run p (u.tangent y) y
def firstValue (_ : Flight p) :=
  (p.j+(1-p.A)*off p+p.q*(off p)^2-dip p)/(g p+2*p.q*dip p)

theorem run_eq (hy : 0<y) (m : ℝ) : run p m y=(vel (model p) (rail p m y,y)).2 := by
  simp [vel,hom,model]
  unfold run rail g
  field_simp
  ring

theorem run_pos (hy : 0<y) : 0<run p (u.tangent y) y := by
  rw [run_eq hy]
  exact u.normal_pos hy

include u in
theorem initial_speed : 0<g p-dip p := by
  have := u.good.force
  have := u.good.positive
  exact sub_pos.mpr (div_lt_self (by assumption) (by linarith))

theorem value_eq : res p u.firstValue 0=0 := by
  have := u.good.force
  have := u.good.positive
  have hh : 0<dip p := by unfold dip;positivity
  have hk : 0<g p+2*p.q*dip p := by positivity
  have he : u.firstValue*(g p+2*p.q*dip p)=p.j+(1-p.A)*off p+p.q*(off p)^2-dip p :=
    div_mul_cancel₀ _ hk.ne'
  unfold res
  linear_combination -he

theorem tangent_low : Tendsto u.tangent (𝓝[>] 0) (𝓝 u.firstValue) := u.end_low u.value_eq

theorem tangent_rate (hy : 0<y) : HasDerivAt u.tangent (u.ratioTerm y/y) y := by
  apply (u.slope_rate hy).congr_deriv
  unfold ratioTerm
  rw [run_eq hy,div_div,mul_comm]

theorem ratioTerm_cont (hy : 0<y) : ContinuousAt u.ratioTerm y := by
  have ht := (u.tangent_rate hy).continuousAt
  have hn := (u.run_pos hy).ne'
  unfold ratioTerm
  have hv : ContinuousAt (fun y => res p (u.tangent y) y) y := by unfold res;fun_prop
  have hw : ContinuousAt (fun y => run p (u.tangent y) y) y := by unfold run;fun_prop
  exact hv.div hw hn

theorem ratioTerm_low : Tendsto u.ratioTerm (𝓝[>] 0) (𝓝 0) := by
  have hv := u.tangent_low.prodMk_nhds (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hp : Continuous (fun z : Plane => res p z.1 z.2) := by unfold res;fun_prop
  have hq : Continuous (fun z : Plane => run p z.1 z.2) := by unfold run;fun_prop
  have hh := (hp.tendsto _).comp hv
  have hk := (hq.tendsto _).comp hv
  change Tendsto _ _ (𝓝 (res p u.firstValue 0)) at hh
  rw [u.value_eq] at hh
  have hn : run p u.firstValue 0≠0 := by simpa [run] using u.initial_speed.ne'
  have hc := hh.div hk hn
  rw [zero_div] at hc
  exact hc

def reverseRes (p : Params) (z : Plane) :=
  (p.C+z.1-p.k*z.1^2)+(p.e+(1-p.A)*z.1+((2*p.q-1)*z.1+1)*off p)*z.2+
    (p.j+(1-p.A)*off p+p.q*(off p)^2-z.1*g p-(2*p.q*z.1+1)*dip p)*z.2^2
def reverseRun (p : Params) (z : Plane) := z.1+off p*z.2+(g p-dip p)*z.2^2

theorem ratioTerm_high : Tendsto u.ratioTerm atTop (𝓝 0) := by
  have hv := u.end_high.prodMk_nhds (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hp : Continuous (reverseRes p) := by unfold reverseRes;fun_prop
  have hq : Continuous (reverseRun p) := by unfold reverseRun;fun_prop
  obtain ⟨hs,he,_⟩ := u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg
  have h₁ : reverseRes p (slope u.b,0)=0 := by simp [reverseRes];linarith only [he]
  have h₂ : reverseRun p (slope u.b,0)≠0 := by simpa [reverseRun] using hs.ne'
  have hc := ((hp.tendsto _).comp hv).div ((hq.tendsto _).comp hv) h₂
  rw [h₁,zero_div] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  change reverseRes p (u.tangent y,y⁻¹)/reverseRun p (u.tangent y,y⁻¹)=u.ratioTerm y
  have ht : reverseRes p (u.tangent y,y⁻¹)*y^2=res p (u.tangent y) y := by
    dsimp [reverseRes,res]
    field_simp
    ring
  have hu : reverseRun p (u.tangent y,y⁻¹)*y^2=run p (u.tangent y) y := by
    dsimp [reverseRun,run]
    field_simp
  unfold ratioTerm
  rw [←ht,←hu,mul_div_mul_right _ _ (pow_ne_zero 2 hy.ne')]

end Chambers.Bautin.Sky.Flight
