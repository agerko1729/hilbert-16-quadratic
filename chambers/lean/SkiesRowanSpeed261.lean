import SkiesYewPressure261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Rowan
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (speed pull)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

open Bautin.Sky (off dip g res)
open Bautin.Sky.Pull (Q_D Qy)
open FourCycles.Confinement (c₁ c₂)
variable {v:Flight p}

def S (v:Flight p) (y:ℝ):=Yew.speed v y/(1+y)^2
def s (y:ℝ):=y/(1+y)
def poly (p:Params) (z:ℝ):=p.C*z^4+p.e*z^3*(1-z)+(p.j-p.A*p.t)*z^2*(1-z)^2+c₁ p*z*(1-z)^3+c₂ p*(1-z)^4
def H (p:Params) (z c:ℝ):=(1+p.q-2*z)*c^2+(z-p.A*(1-z))*c+poly p z
theorem pos (v:Flight p) (hy:0<y):0<S v y:=div_pos (v.run_pos hy) (sq_pos_of_pos (add_pos zero_lt_one hy))
theorem s_mem (hy:0<y):s y∈Ioo (0:ℝ) 1:=⟨div_pos hy (add_pos zero_lt_one hy),(div_lt_one (add_pos zero_lt_one hy)).mpr (by linarith)⟩
theorem s_D (hy:0<y):HasDerivAt s (1/(1+y)^2) y:=by
  apply ((hasDerivAt_id' y).fun_div ((hasDerivAt_id' y).const_add 1) (add_pos zero_lt_one hy).ne').congr_deriv
  ring
theorem poly_s (p:Params) (hy:0<y):poly p (s y)=Fence.Two.quartic p y/(1+y)^4:=by
  unfold poly s Fence.Two.quartic c₁ c₂
  field_simp;ring
theorem speed_D (v:Flight p) (hy:0<y):
    HasDerivAt (Yew.speed v) (((1+p.q)*(Yew.speed v y)^2+(y-p.A)*(1+y)*Yew.speed v y+
      Fence.Two.quartic p y)/(y*Yew.speed v y)) y:=by
  apply (Q_D (v.tangent_rate hy) p).congr_deriv
  have he:Flight.run p (v.tangent y) y≠0:=(v.run_pos hy).ne'
  have hv:=v.good.positive
  unfold Flight.ratioTerm Yew.speed;field_simp
  simp only [Qy,Flight.run,res,Bautin.Sky.railA,Bautin.Sky.railB,off,dip,g,Params.k,Params.t,Fence.Two.quartic]
  field_simp;ring
theorem rate (v:Flight p) (hy:0<y):HasDerivAt (S v) (H p (s y) (S v y)/(y*S v y)) y:=by
  have hs:0<Yew.speed v y:=v.run_pos hy
  have h₁:(1+y)^2≠0:=by positivity
  apply ((speed_D v hy).fun_div (((hasDerivAt_id' y).const_add 1).fun_pow 2) h₁).congr_deriv
  unfold H;rw [poly_s p hy];unfold s S;field_simp;ring
theorem low (v:Flight p):Tendsto (S v) (𝓝[>] 0) (𝓝 (g p-dip p)):=by
  let F:=fun z:Plane=>Flight.run p z.1 z.2/(1+z.2)^2
  have he:ContinuousAt F (v.firstValue,0):=by unfold F Flight.run;fun_prop (disch:=norm_num)
  have hr:=he.tendsto.comp (v.tangent_low.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  rw [show F (v.firstValue,0)=g p-dip p by simp [F,Flight.run]] at hr;exact hr
theorem high (v:Flight p):Tendsto (S v) atTop (𝓝 (Bautin.Sky.slope v.b)):=by
  let F:=fun z:Plane=>Flight.reverseRun p z/(1+z.2)^2
  have he:ContinuousAt F (Bautin.Sky.slope v.b,0):=by unfold F Flight.reverseRun;fun_prop (disch:=norm_num)
  have hr:=he.tendsto.comp (v.end_high.prodMk_nhds (tendsto_inv_atTop_zero : Tendsto (fun y:ℝ=>y⁻¹) atTop (𝓝 0)))
  rw [show F (Bautin.Sky.slope v.b,0)=Bautin.Sky.slope v.b by simp [F,Flight.reverseRun]] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simp only [comp_apply,F,Flight.reverseRun,S,Yew.speed,Flight.run]
  field_simp;ring
end Chambers.Skies.Median.Haven.Rowan
