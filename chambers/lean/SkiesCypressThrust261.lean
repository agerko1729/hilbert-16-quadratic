import SkiesCypressRobust261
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

variable {r s:ℝ}
namespace Critical
variable (h:Critical m p D z)
include h
theorem bundle_ct (hr:r≠0):
    let u:=(z.1,r • (vector p z).2)
    ContinuousAt (fun w:Point×Base=>fraction (fit p w.1.2) w.2) u ∧ContinuousAt (bundle p) u:=by
  let u:=(z.1,r • (vector p z).2)
  have hv:ContinuousAt (fun w:Point×Base=>V (fit p w.1.2)) u:=by
    have ha:0<u.1.2.1:=h.area.pos
    have hq:=h.q
    simp only [V,Params.direction,b₀,Variation.lam,Params.k,Params.t,fit]
    fun_prop (disch:=positivity)
  have hk:ContinuousAt (fun w:Point×Base=>κ (fit p w.1.2)) u:=
    h.κ_ct.comp (f:=fun w:Point×Base=>(w.1,z.2)) (x:=u) (continuousAt_fst.prodMk continuousAt_const)
  have hb:ContinuousAt (fun w:Point×Base=>fraction (fit p w.1.2) w.2) u:=
    continuousAt_snd.fst.div hv.fst (Bautin.Sky.Press.stem h.area).ne
  have he:fraction (fit p u.1.2) u.2≠0:=(fraction_eq h.area _ _ _).trans_ne hr
  have hn:=h.active.ne'
  exact ⟨hb,continuousAt_fst.prodMk ((((hv.snd.snd.sub (continuousAt_snd.snd.snd.div hb he)).div hk hn).prodMk
    ((hv.snd.fst.sub (continuousAt_snd.snd.fst.div hb he)).div hk hn)))⟩
theorem thrust (hd:0<z.2.1) (he:0<z.2.2) (hs:0<s*r):
    ∀ᶠw in 𝓝 (z.1,r • (vector p z).2),Area (fit p w.1.2)→D w.1=0→pushes (fit p w.1.2) w.2 s:=by
  have hr:=right_ne_zero_of_mul hs.ne'
  obtain ⟨hc,hb⟩:=h.bundle_ct hr
  have hh:=hb.tendsto
  rw [bundle_eq h hr] at hh
  have hu:0<s*fraction (par p z) (r • (vector p z).2):=by rw [vector,fraction_eq h.area];exact hs
  filter_upwards [hh.eventually (robust h),hh.snd_nhds.fst_nhds.eventually_const_lt hd,
    hh.snd_nhds.snd_nhds.eventually_const_lt he,hh.eventually (h.κ_ct.eventually_const_lt h.active),
    (hc.const_mul s).eventually_const_lt hu] with w ha hd he hk ht hp hz
  have hn:w.2.1≠0:=fun e=>right_ne_zero_of_mul ht.ne' (by rw [fraction,e,zero_div])
  have hl:=ha hp hz hd he s _ ht
  change pushes (fit p w.1.2) (fraction (fit p w.1.2) w.2 • (pull (fit p w.1.2) (debt _ _) (fee _ _)).2) s at hl
  rwa [unroll hp hk w.2 hn] at hl
end Critical
end Chambers.Skies.Median.Haven.Cypress