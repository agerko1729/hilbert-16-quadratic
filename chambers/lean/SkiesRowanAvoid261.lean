import SkiesRowanRelease261
import SkiesSycamorePick261
import SkiesRowanBound261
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


open Dune.Course (Track Lift pace)
open Sycamore (Twin Plot)
open Bautin.Sky.Pull (edited)
theorem avoid {g:ℝ→Params} {n:ℝ→Plane} {a t:ℝ} {k:Base} (h:Track g k a t)
    (hm:ContinuousAt n t) (hp:Plot (g t) (n t)) (hd:Cypress.pushes (g t) k 1)
    (hv:∀ᶠx in 𝓝[<] t,Twin (g x) (n x)):¬Nonempty (Flight (g t)):=by
  rintro ⟨u⟩
  obtain ⟨l,r,hr,he⟩:=hd u
  let J:=fun x=>Flight.run (g x) (l.left (pace g k t x) (n x).2) (n x).2
  have hA:=h.A.continuousAt
  have hP:=hp.pos
  have hQ:=hp.q
  have hk:ContinuousAt J t:=by
    have hb:ContinuousAt (fun x=>l.left (pace g k t x) (n x).2) t:=
      ((u.tangent_rate hP).continuousAt.comp (f:=fun x=>(n x).2) hm.snd).add
      (h.paceD.continuousAt.mul ((l.slope _ hP).continuousAt.comp (f:=fun x=>(n x).2) hm.snd))
    have hq:ContinuousAt (fun x=>(g x).q) t:=h.code.fst.fst
    unfold J Flight.run off Bautin.Sky.dip Bautin.Sky.g
    fun_prop (disch:=positivity)
  have h₀:0<J t:=by simpa [J,Lift.left,edited] using u.run_pos hp.pos
  obtain ⟨x,hh,hx,hk⟩:=(hv.and ((l.trend h (.inr rfl) hr he).and
    ((hk.eventually_mem (Ioi_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w,hw⟩:=l.lee hh.toPlot.sun (h.q x) (fun y hy=>by linarith only [hx y hy])
  let b:=hh.toPlot.bay
  apply Dune.no_lee b hh.toPlot.finite hh.descends w
  apply pos_of_mul_pos_left _ hh.pos.le
  change 0<(w.path (n x).2-(n x).1)*(n x).2
  rw [←w.span_eq _ hh.pos,w.span_run,←evalu,b.zero,Prod.snd_zero,sub_zero,hw]
  exact hk
end Chambers.Skies.Median.Haven.Rowan