import SkiesCypressCosts261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Cypress
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

variable {z:Signal} {a b L H:ℝ}

namespace Critical
variable (h:Critical m p D z)
include h
theorem enough (ht:t∈Icc 0 (m.time z.1)) (a:ℝ):ContinuousAt (fun x:Signal×ℝ=>surplus m p x.1 x.2 a) (z,t):=by
  have hY:ContinuousAt (fun x:Signal×ℝ=>(m.run x.1.1 x.2).2) (z,t):=(h.run_ct ht).snd
  have hK:ContinuousAt (fun x:Signal×ℝ=>κ (par p x.1)) (z,t):=h.κ_ct.comp_of_eq (continuousAt_fst (p:=(z,t))) rfl
  have hA:ContinuousAt (fun x:Signal×ℝ=>(par p x.1).A) (z,t):=by unfold par fit;fun_prop
  have hW:=h.W ht
  have hB:=h.cost_ct ht
  have hn: (m.run z.1 t).2≠0:=(h.reg.upper _ ht).ne'
  unfold surplus worth;dsimp only
  fun_prop (disch:=exact hn)
theorem identity (a:ℝ):last m p D z a=a:=by
  unfold last endpt
  rw [show pull (par p z) z.2.1 z.2.2=vector p z from rfl,h.level,zero_mul,add_zero]
  have hu:Regular m (par p z) D z.1:=regular_fit h.reg
  rw [value hu (right_mem_Icc.mpr hu.period_pos.le),weighted_unit hu h.zero h.neutral,one_mul]
theorem final_ct (a:ℝ):ContinuousAt (fun z=>last m p D z a) z:=by
  have hn:ContinuousAt (fun z:Signal=>m.normal (par p z) z.1) z:=h.reg.normal_reg.continuousAt.comp_of_eq (continuousAt_fst (p:=z)) rfl
  have hd:ContinuousAt (fderiv ℝ D) z.1:=(show ContDiffAt ℝ 1 _ _ from h.reg.ddisp.fderiv_right (by norm_num)).continuousAt
  have hc:ContinuousAt (fun z:Signal=>col D (pull (par p z) z.2.1 z.2.2) z.1) z:=
    (hd.comp_of_eq (continuousAt_fst (p:=z)) rfl).clm_apply h.vec
  have ht:ContinuousAt (fun z:Signal=>normW m (par p z) z.1 (m.time z.1)) z:=
    (h.W (right_mem_Icc.mpr h.reg.period_pos.le)).comp (f:=fun z:Signal=>(z,m.time z.1)) (continuousAt_id.prodMk h.mtime)
  exact ht.mul (continuousAt_const.add (hc.mul hn))
theorem excess (ht:t∈Icc 0 (m.time z.1)):ContinuousAt (fun x:Signal=>Y m x t-(par p x).A) z:=by
  have hY:ContinuousAt (fun x:Signal=>Y m x t) z:=
    (h.run_ct ht).snd.comp (f:=fun z:Signal=>(z,t)) (continuousAt_id.prodMk continuousAt_const)
  exact hY.sub (by unfold par fit;fun_prop)
end Critical
def slope (m:Maps) (p:Params) (z:Signal) (t:ℝ):=(1+Y m z t)/Y m z t*((par p z).A-Y m z t)
theorem linear (m:Maps) (p:Params) (z:Signal) (t a b:ℝ):
    surplus m p z t a-surplus m p z t b=slope m p z t*(a-b):=by unfold surplus worth slope Y;dsimp only;ring
theorem bound {f:ℝ→ℝ} {d:ℝ} (hf:∀a b,f a-f b=d*(a-b)) (h:a∈Icc L H):
    min (f L) (f H)≤f a∧f a≤max (f L) (f H):=by
  have hl:=hf a L
  have hh:=hf H a
  rcases le_total 0 d with hd|hd
  · exact ⟨(min_le_left ..).trans (sub_nonneg.mp (hl.trans_ge (mul_nonneg hd (sub_nonneg.mpr h.1)))),
      (sub_nonneg.mp (hh.trans_ge (mul_nonneg hd (sub_nonneg.mpr h.2)))).trans (le_max_right ..)⟩
  exact ⟨(min_le_right ..).trans (sub_nonpos.mp (hh.trans_le (mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr h.2)))),
    (sub_nonpos.mp (hl.trans_le (mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr h.1)))).trans (le_max_left ..)⟩
theorem finite_bound (hs:slope m p z t≠0):∃a,surplus m p z t a<0:=by
  refine ⟨(-1-surplus m p z t 0)/slope m p z t,?_⟩
  have he:=linear m p z t ((-1-surplus m p z t 0)/slope m p z t) 0
  rw [sub_zero,mul_div_cancel₀ _ hs] at he
  linarith only [he]
theorem stop_bound (h:Critical m p D z) (L H:ℝ) (he:0<e):
    ∀ᶠw in 𝓝 z,∀a∈Icc L H,last m p D w a-a<e:=by
  have hk(a:ℝ):∀ᶠw in 𝓝 z,last m p D w a-a<e:=(h.final_ct a |>.sub continuousAt_const).eventually_lt_const (by simpa only [Pi.sub_apply,h.identity,sub_self] using he)
  filter_upwards [hk L,hk H] with w hL hH a ha
  have hd(x y:ℝ):(last m p D w x-x)-(last m p D w y-y)=(normW m (par p w) w.1 (m.time w.1)-1)*(x-y):=by
    unfold last endpt;ring
  exact (bound (f:=fun a=>last m p D w a-a) hd ha).2.trans_lt (max_lt hL hH)
end Chambers.Skies.Median.Haven.Cypress