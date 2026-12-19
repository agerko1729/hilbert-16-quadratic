import SkiesJuniperTie261
import SkiesJuniperGuard261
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

open Cypress (fraction fraction_eq bundle_eq debt fee pushes)
variable {l:Base→Plane} {r s:ℝ}
theorem robust (h:Critical m p D z) (hv:m.sec=sect l):
    ∀ᶠw in 𝓝 z,Span (par p w)→0<w.2.1→0<w.2.2→
      ∀s r:ℝ,0<s*r→pushes (par p w) (r • (vector p w).2) s:=by
  filter_upwards [free h,h.κ_ct.eventually_const_lt h.active,continuousAt_fst.eventually h.reg.eventually]
    with w hw hk hu hp hd he s r hs v
  have hu:Regular m (par p w) D w.1:=regular_fit hu
  have hz:(m.run w.1 0).2=(m.run w.1 (m.time w.1)).2:=by
    change (m.z _).2=(m.z _).2
    rw [hu.start.self_of_nhds,hu.returns.self_of_nhds,hv]
    simp [sect,launch,rad]
  obtain ⟨b⟩:=space_or v hu hp hd he (fun hn=>hw (failure v hu hp hk rfl hz hn))
  obtain ⟨k⟩:=b.paste
  refine ⟨tie k hp r,s*r*κ (par p w)*k.r,mul_pos (mul_pos hs hk) k.pos,fun y hy=>?_⟩
  rw [vector,balance k hp hy r]
  linarith only [mul_le_mul_of_nonneg_left (k.loss y hy) (mul_pos hs hk).le]

theorem unroll (h:Span p) (he:0<κ p) (k:Base) (ht:k.1≠0):
    fraction p k • (pull p (debt p k) (fee p k)).2=k:=by
  have hs: (V p).1≠0:=(stem h).ne
  have hu:fraction p k≠0:=div_ne_zero ht hs
  rw [Yew.pull_eq]
  refine Prod.ext (div_mul_cancel₀ k.1 hs) (Prod.ext ?_ ?_)
  · change fraction p k*((V p).2.1-κ p*fee p k)=k.2.1
    unfold fee;field_simp;ring
  change fraction p k*((V p).2.2-κ p*debt p k)=k.2.2
  unfold debt;field_simp;ring

theorem thrust (h:Critical m p D z) (hv:m.sec=sect l) (hd:0<z.2.1) (he:0<z.2.2) (hs:0<s*r):
    ∀ᶠw in 𝓝 (z.1,r • (vector p z).2),Span (fit p w.1.2)→pushes (fit p w.1.2) w.2 s:=by
  have hr:=right_ne_zero_of_mul hs.ne'
  obtain ⟨hc,hb⟩:=h.bundle_ct hr
  have hh:=hb.tendsto
  rw [bundle_eq h hr] at hh
  have hu:0<s*fraction (par p z) (r • (vector p z).2):=by rw [vector,fraction_eq h.area];exact hs
  filter_upwards [hh.eventually (robust h hv),hh.snd_nhds.fst_nhds.eventually_const_lt hd,
    hh.snd_nhds.snd_nhds.eventually_const_lt he,hh.eventually (h.κ_ct.eventually_const_lt h.active),
    (hc.const_mul s).eventually_const_lt hu] with w ha hd he hk ht hp
  have hn:w.2.1≠0:=fun e=>right_ne_zero_of_mul ht.ne' (by rw [fraction,e,zero_div])
  have hl:=ha hp hd he s _ ht
  change pushes (fit p w.1.2) (fraction (fit p w.1.2) w.2 • (pull (fit p w.1.2) (debt _ _) (fee _ _)).2) s at hl
  rwa [unroll hp hk w.2 hn] at hl

end Chambers.Skies.Median.Haven.Juniper