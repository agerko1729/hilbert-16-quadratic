import SkiesCypressSurplus261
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
theorem zero_mem:0∈Icc (0:ℝ) (m.time z.1):=left_mem_Icc.mpr h.reg.period_pos.le
theorem slope_ct (ht:t∈Icc 0 (m.time z.1)):ContinuousAt (fun w=>slope m p w t) z:=by
  have hy:ContinuousAt (fun w:Signal=>Y m w t) z:=
    (h.run_ct ht).snd.comp (f:=fun w:Signal=>(w,t)) (continuousAt_id.prodMk continuousAt_const)
  have ha:ContinuousAt (fun w:Signal=>(par p w).A) z:=by unfold par fit;fun_prop
  exact ((continuousAt_const.add hy).div hy (h.reg.upper _ ht).ne').mul (ha.sub hy)
theorem fixed_ct (ht:t∈Icc 0 (m.time z.1)) (a:ℝ):ContinuousAt (fun w=>surplus m p w t a) z:=
  (h.enough ht a).comp (f:=fun w:Signal=>(w,t)) (continuousAt_id.prodMk continuousAt_const)
theorem bounds:∃L H,∀ᶠw in 𝓝 z,∀g:Shape m p D w,g.X 0∈Icc L H:=by
  obtain ⟨t,ht,hh⟩:=tall (regular_fit h.reg) h.q rfl h.low h.zero h.neutral
  have hw:=Ioo_subset_Icc_self ht
  have hu:=h.reg.upper 0 h.zero_mem
  have hl:0<slope m p z 0:=mul_pos (div_pos (add_pos zero_lt_one hu) hu) (sub_pos.mpr h.low)
  have hu:=h.reg.upper t hw
  have hh:slope m p z t<0:=mul_neg_of_pos_of_neg (div_pos (add_pos zero_lt_one hu) hu) (sub_neg.mpr hh)
  obtain ⟨L,hL⟩:=finite_bound hl.ne'
  obtain ⟨H,hH⟩:=finite_bound hh.ne
  refine ⟨L,H,?_⟩
  filter_upwards [h.mtime.eventually_const_lt ht.2,(h.slope_ct h.zero_mem).eventually_const_lt hl,
    (h.slope_ct hw).eventually_lt_const hh,(h.fixed_ct h.zero_mem L).eventually_lt_const hL,
    (h.fixed_ct hw H).eventually_lt_const hH] with w ht' hl hh hL hH g
  have hm:0∈Icc (0:ℝ) (m.time w.1):=left_mem_Icc.mpr (ht.1.trans ht').le
  have hw:t∈Icc 0 (m.time w.1):=⟨ht.1.le,ht'.le⟩
  have h₁:0<surplus m p w 0 (g.X 0):=g.bill 0 hm
  have h₂:0<surplus m p w t (g.X t):=g.bill t hw
  have h₃:0<slope m p w 0*(g.X 0-L):=by rw [←linear];exact sub_pos.mpr (hL.trans h₁)
  have h₄:0<slope m p w t*(g.X t-H):=by rw [←linear];exact sub_pos.mpr (hH.trans h₂)
  exact ⟨(sub_pos.mp (pos_of_mul_pos_right h₃ hl.le)).le,(g.mono hm hw ht.1.le).trans
    (sub_neg.mp (neg_of_mul_pos_right h₄ hh.le)).le⟩
theorem band:∃L H,∀ᶠw in 𝓝 z,∀g:Shape m p D w,∀t∈Icc 0 (m.time w.1),g.X t∈Icc L H:=by
  obtain ⟨L,H,hg⟩:=h.bounds
  refine ⟨L,H+1,?_⟩
  filter_upwards [hg,stop_bound h L H zero_lt_one] with w hw hd g t ht
  have ht' := ht.1.trans ht.2
  have hh:=g.mono (left_mem_Icc.mpr ht') ht ht.1
  have hi:=g.mono ht (right_mem_Icc.mpr ht') ht.2
  rw [g.stop] at hi
  have he:=hd _ (hw g)
  change g.X t≤last m p D w (g.X 0) at hi
  exact ⟨(hw g).1.trans hh,by linarith only [he,hi,(hw g).2]⟩
end Critical
end Chambers.Skies.Median.Haven.Cypress