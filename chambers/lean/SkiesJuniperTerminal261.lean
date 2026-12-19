import SkiesJuniperFailure261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Juniper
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


open Holly (Span)

open Cypress (cost normW worth value Fails Signal par surplus vector Critical regular_fit)
variable {z:Signal} {a b L H:ℝ}

theorem station (h:Regular m p D u) (hu:u.2=base p) (hz:D u=0) (hr:col D rad u=0)
    (hv:col D (pull p d e) u=0) (a:ℝ):endpt m p D u d e a=a:=by
  have hh:m.run u 0=m.sec u:=h.start.self_of_nhds
  rw [endpt,value h (right_mem_Icc.mpr h.period_pos.le),weighted_unit h hz hr,one_mul]
  unfold cost
  rw [h.closed hz,h.terminal hz]
  unfold col at hv
  rw [hv,zero_smul,add_zero,hu,original]
  dsimp [wedge];ring
theorem same (h:Critical m p D z) (a:ℝ):last m p D z a=a:=
  station (regular_fit h.reg) rfl h.zero h.neutral h.level a
theorem final_ct (h:Critical m p D z) (a:ℝ):ContinuousAt (fun z=>last m p D z a) z:=by
  have h₁:=right_mem_Icc.mpr h.reg.period_pos.le
  have ht:ContinuousAt (fun z:Signal=>normW m (par p z) z.1 (m.time z.1)) z:=
    (h.W h₁).comp (f:=fun z:Signal=>(z,m.time z.1)) (continuousAt_id.prodMk h.mtime)
  have hu:ContinuousAt (fun z:Signal=>cost m (par p z) z.1 z.2.1 z.2.2 (m.time z.1)) z:=
    (h.cost_ct h₁).comp (f:=fun z:Signal=>(z,m.time z.1)) (continuousAt_id.prodMk h.mtime)
  have hv:ContinuousAt (fun z:Signal=>cost m (par p z) z.1 z.2.1 z.2.2 0) z:=
    (h.cost_ct h.zero_mem).comp (f:=fun z:Signal=>(z,0)) (continuousAt_id.prodMk continuousAt_const)
  exact ht.mul ((continuousAt_const.add hv).sub hu)
theorem stop_bound (h:Critical m p D z) (L H:ℝ) (he:0<e):
    ∀ᶠw in 𝓝 z,∀a∈Icc L H,last m p D w a-a<e:=by
  have hk(a:ℝ):∀ᶠw in 𝓝 z,last m p D w a-a<e:=(final_ct h a |>.sub continuousAt_const).eventually_lt_const (by simpa only [Pi.sub_apply,same h,sub_self] using he)
  filter_upwards [hk L,hk H] with w hL hH a ha
  have hd(x y:ℝ):(last m p D w x-x)-(last m p D w y-y)=(normW m (par p w) w.1 (m.time w.1)-1)*(x-y):=by
    unfold last endpt;ring
  exact (Cypress.bound (f:=fun a=>last m p D w a-a) hd ha).2.trans_lt (max_lt hL hH)

end Chambers.Skies.Median.Haven.Juniper