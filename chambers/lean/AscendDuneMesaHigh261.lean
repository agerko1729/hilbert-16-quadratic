import AscendDuneMesaCut261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Mesa
open Bautin.Sky (g off railA res)
open Bautin.Sky.Flight (run)
open Arch.Arc
variable {p:Params} (u:Flight p) {a b t s:ℝ}
local notation "N" => Bautin.Sky.slope
local notation "δ₀"=>Bautin.Sky.dip

variable {l d n:ℝ}
def gain (l y:ℝ):=y*test p y-(y+l)*Q u y
theorem rise (h:Range p) (l:ℝ) (hl:0<l):∃M v:ℝ,1<M∧0<v∧∀y,M≤y→0<test p y∧v*y^3≤gain u l y:=by
  let f:=fun z:Plane=>(1-p.A*z.1)*(z.1+1)-(off p*z.1+p.q*δ₀ p*z.1^2)/1000-(1+l*z.1)*(z.2+off p*z.1+(g p-δ₀ p)*z.1^2)
  have hF:Continuous f:=by unfold f;fun_prop
  have h₀:f (0,N u.b)=1-N u.b:=by simp [f]
  have ht:Tendsto (fun y:ℝ=>f (y⁻¹,u.tangent y)) atTop (𝓝 (1-N u.b)):=by
    rw [←h₀];exact (hF.tendsto _).comp (tendsto_inv_atTop_zero.prodMk_nhds u.end_high)
  have hv:=sub_pos.mpr (north u h).2
  obtain ⟨M,hM⟩:=eventually_atTop.mp (ht.eventually (Ioi_mem_nhds (half_lt_self hv)))
  refine ⟨max M p.A+1,(1-N u.b)/2,by linarith only [h.pos,le_max_right M p.A],half_pos hv,fun y hy=>?_⟩
  have hr:=hM y (by linarith only [hy,le_max_left M p.A])
  have hA:p.A<y:=by linarith only [hy,le_max_right M p.A]
  have he:=h.pos.trans hA
  have hh:gain u l y=f (y⁻¹,u.tangent y)*y^3:=by unfold gain test Q run bonus f;field_simp <;>ring
  have hG:(1-N u.b)/2*y^3≤gain u l y:=hh.symm ▸ mul_le_mul_of_nonneg_right hr.le (by positivity)
  refine ⟨?_,hG⟩
  unfold gain at hG
  have hQ:0<Q u y:=u.run_pos he
  exact pos_of_mul_pos_right (by linarith only [hG,mul_pos (half_pos hv) (pow_pos he 3),mul_pos (add_pos he hl) hQ]) he.le
theorem finite_bound (l M:ℝ):∃B>0,∀y∈Ioc 0 M, -B≤test p y ∧ -B≤y*gain u l y ∧ -B≤y*test p y:=by
  obtain ⟨C,_,hC⟩:=u.tangent_bound
  let S:=Icc 0 M ×ˢ Icc (-C) C
  let f:=fun z:Plane=>min (test p z.1) (min
    (z.1*(z.1*test p z.1-(z.1+l)*run p z.2 z.1)) (z.1*test p z.1))
  have hS:IsCompact S:=isCompact_Icc.prod isCompact_Icc
  have hF:Continuous f:=by unfold f test bonus run;fun_prop
  obtain ⟨B,hB⟩:=(hS.image hF).bddBelow
  refine ⟨|B|+1,by positivity,fun y hy=>?_⟩
  have he:(y,u.tangent y)∈S:=⟨Ioc_subset_Icc_self hy,abs_le.mp (hC y hy.1)⟩
  have hv:-(|B|+1)≤f (y,u.tangent y):=le_trans (by linarith only [neg_abs_le B]) (hB (mem_image_of_mem f he))
  simpa only [f,le_min_iff,gain,Q] using hv

end Mesa

end Chambers.Ascend.Dune
