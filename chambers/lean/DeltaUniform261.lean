import DeltaCape261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
open FourCycles (Params)
open ChamberPressure (Branch)
variable {p:Params} {σ:ℝ}
open Dock (baseC)
variable {δ a q:ℝ}
def screen (δ x:ℝ) (z:ℝ×ℝ):Space:=((-z.1,z.2/Real.sqrt (baseC z.1+δ)),x)
theorem breg (hq:q∈Ioo (-1/2) 0):ContinuousAt baseC q:=by
  have h₁:0<1-q:=by linarith only [hq.2]
  have h₂:0<1+2*q:=by linarith only [hq.1]
  unfold baseC
  fun_prop (disch:=positivity)
theorem screen_basis (hd:0<δ) (hq:q∈Ioo (-1/2) 0) (hy:y∈Icc 0 1):
    Basis (screen δ 0 (q,y)):=by
  have h₁:0<1-q:=by linarith only [hq.2]
  have h₂:0<1+2*q:=by linarith only [hq.1]
  have hg:=Dock.lower_pos hq.1 hq.2
  have hv:=add_pos hg hd
  refine ⟨neg_pos.mpr hq.2,by change -q<1/2;linarith only [hq.1],?_⟩
  have hz: -q*(1- -q)*t (screen δ 0 (q,y))^2=(1-q)*baseC q:=by
    have hr:t (screen δ 0 (q,y))=(1+2*q)⁻¹:=by simp [t,H,screen]
    rw [hr,baseC];field_simp;ring
  change -q*(1- -q)*t (screen δ 0 (q,y))^2*(y/Real.sqrt (baseC q+δ))^2 < 1+ -q
  rw [hz,←sub_eq_add_neg,div_pow,Real.sq_sqrt hv.le, mul_assoc, ←mul_div_assoc]
  apply mul_lt_of_lt_one_right h₁
  apply (div_lt_one hv).mpr
  exact (mul_le_of_le_one_right hg.le (by nlinarith only [hy.1,hy.2])).trans_lt (lt_add_of_pos_right _ hd)
theorem ban (hd:0<δ) (h:Icc a b⊆Ioo (-1/2) 0):
    ∀ᶠ x in 𝓝 (0:ℝ),∀ z∈Icc a b ×ˢ Icc 0 1,0<x → ∀ l u,¬Nonempty (Ring (screen δ x z) l u):=by
  apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
  rintro ⟨q,y⟩ ⟨hq,hy⟩
  have hv:=h hq
  have hh:=screen_basis hd hv hy
  have ht:=hh.silent rfl (div_nonneg hy.1 (Real.sqrt_nonneg _))
  have hg:ContinuousAt (fun z:ℝ×(ℝ×ℝ)=>baseC z.2.1) (0,q,y):=(breg hv).comp (f:=fun z:ℝ×(ℝ×ℝ)=>z.2.1) (x:=(0,q,y)) (by fun_prop)
  have hc:ContinuousAt (fun z:ℝ×(ℝ×ℝ)=>screen δ z.1 z.2) (0,q,y):=by
    have hx:Real.sqrt (baseC q+δ)≠0:=(Real.sqrt_pos.mpr (add_pos (Dock.lower_pos hv.1 hv.2) hd)).ne'
    unfold screen
    fun_prop (disch:=assumption)
  exact hc.tendsto.eventually ht
end Chambers.Jetty.Triangle