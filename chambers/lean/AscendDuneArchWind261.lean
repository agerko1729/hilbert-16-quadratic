import AscendDuneArchRide261
import AscendDuneNoBreeze261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Bautin.Sky (Lee)
open Dune.Course (Track Lift pace)
open Bautin.Sky.Pull (edited)
theorem Near.avoids (h:Near f c) (hn:Nurture 1 false (codeP c))
    (u:Lee c) (hv:0<Flight.run c (u.tangent c.A) c.A) : False:=by
  have hr:=h.toWeak.rest
  have hh:Rest (param (codeP c)):=by simpa using hr
  obtain ⟨a,ha,hu,hz,_⟩:=Shelf.branch hh.left (b:=vertex (param (codeP c))) hh.pos hh.zero hh.positive
  rw [Shelf.recover] at ha
  have hf:0<u.span (a (codeP c)):=by
    rw [ha,u.span_run,←evalu,hr.zero,Prod.snd_zero,sub_zero]
    exact hv
  have hg:0<(a (codeP c)).2:=by rw [ha];exact h.pos
  have hm:∀ᶠ w in 𝓝 (codeP c),0<(a w).2 ∧ 0<u.span (a w):=
    (hu.continuousAt.snd.eventually_mem (Ioi_mem_nhds hg)).and
      (((u.span_cont _ hg).comp hu.continuousAt).eventually_mem (Ioi_mem_nhds hf))
  obtain ⟨d,hd,hh,he,hm⟩:=((Sheet.sign_freq false).and_eventually
    ((cool_reg c).eventually (hn.and (hz.and hm)))).exists
  have hu:side false (codeP (cool c d)).2.2.2:=by rwa [hr.cool_height]
  obtain ⟨m,z,hs⟩:=hh hu
  rw [Shelf.recover] at he hs
  have hh:=hs.toSun.upper_eq hs.pure hm.1 he hs.up hs.zero
  rw [←hh] at hm
  let w:=hs.toSun.bay hs.pure hs.up hs.zero
  let v:=Dune.Stream.liftLee u hd hs.toSun
  have hi:0<w.lip v:=by
    change 0<u.path m.2-m.1
    have hv:=hm.2
    rw [u.span_eq _ hs.up] at hv
    exact pos_of_mul_pos_left hv hs.up.le
  exact no_lee w (Limit.simple_finite_fixed (fun _ he=>(hs.pure _ he).ne') hs.toSun.infinity) hs.falls v hi

def squeeze (p:Params):=Ascend.score p/(p.A*(1+p.A))
def breeze (p:Params):Base:=((V p).1,(V p).2.1-squeeze p,(V p).2.2)
theorem push_front {u:Flight p} (hr:Rest p) (ht:p.θ<0) (hs:0<Ascend.score p):
    ∃l:Lift u,∃r,0<r ∧ ∀y,0<y → r*(1+y)≤(-1)*l.act (breeze p) y:=by
  have hk:κ p=0:=by simp [κ,hr.flat]
  have ha:=hr.toSun.pos
  have hv:0<squeeze p:=by unfold squeeze;positivity
  let h:=hr.toSun.large ht
  let l:=Course.tail u h
  apply l.flex hr.toSun (by norm_num) hv
  intro y hy
  have he:l.act (Course.wind p) y=0:=by simp [l,Course.tail_act u h hy,Course.rem,hk]
  have ht:l.act (breeze p) y=l.act (Course.wind p) y-squeeze p*y:=by
    simp only [Course.Lift.act,Course.signal,breeze,Course.wind,RV,QV,hk]
    ring
  rw [ht,he];linarith
theorem avoid {g:ℝ→Params} {d:Base} (h:Track g d a t) {u:Flight (g t)} (l:Lift u) (hp:Sun (g t))
    (hr:0<b) (he:∀y,0<y → b*(1+y)≤(-1)*l.act d y)
    (hv:∀ᶠx in 𝓝[<] t,Near f (g x) ∧ Nurture 1 false (codeP (g x))):False:=by
  let J:=fun x=>Flight.run (g x) (l.left (pace g d t x) (g x).A) (g x).A
  have hA:=h.A.continuousAt
  have hP:=hp.pos
  have hQ:=hp.left
  have hk:ContinuousAt J t:=by
    have hm:ContinuousAt (fun x=>l.left (pace g d t x) (g x).A) t:=
      ((u.tangent_rate hP).continuousAt.comp (f:=fun x=>(g x).A) hA).add
      (h.paceD.continuousAt.mul ((l.slope _ hP).continuousAt.comp (f:=fun x=>(g x).A) hA))
    have hq:ContinuousAt (fun x=>(g x).q) t:=h.code.fst.fst
    unfold J Flight.run off Bautin.Sky.dip Bautin.Sky.g
    fun_prop (disch:=positivity)
  have h₀:0<J t:=by simpa [J,Lift.left,edited] using u.run_pos hp.pos
  obtain ⟨x,⟨hh,hn⟩,hx,hk⟩:=(hv.and ((l.trend h (.inr rfl) hr he).and
    ((hk.eventually_mem (Ioi_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w,hw⟩:=l.lee hh.toSun (h.q x) (fun y hy=>by linarith only [hx y hy])
  apply hh.avoids hn w
  rw [hw];exact hk
end Arch
end Chambers.Ascend.Dune
