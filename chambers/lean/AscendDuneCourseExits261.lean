import AscendDuneCourseFront261
import AscendDuneCourseDriver261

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
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open Bautin.Sky (Lee)
open Bautin.Sky.Pull (edited recoil)
variable {u:Flight p} {d:Base} {a r:ℝ} {g:ℝ→Params}

open MotionEnds (Before)
theorem Track.above (h:Track g d a t) {u:Flight (g t)} (l:Lift u) (hz:0<m.2)
    (he:(g t).field.eval m=0) (hg:Good (g t)) :
    ∀ᶠx in 𝓝 t,∀m z:Plane,Backing n b (g x) m z →
      0<Flight.run (g x) (l.left (pace g d t x) m.2) m.2:=by
  obtain ⟨v⟩:=Load.thread hg.toSun hz he ((determinant ..).trans_gt (hg.pure _ ((evalu ..).symm.trans he)))
  let f:=fun x=>v.mark (Ascend.base (g x))
  have h₀:f t=m:=v.point
  have hy:0<(f t).2:=by rwa [h₀]
  have hc:ContinuousAt f t:=v.smooth.continuousAt.comp (f:=fun x=>Ascend.base (g x)) h.route.continuousAt
  let J:=fun x=>Flight.run (g x) (l.left (pace g d t x) (f x).2) (f x).2
  have hr:ContinuousAt J t:=by
    have hm:ContinuousAt (fun x=>l.left (pace g d t x) (f x).2) t:=
      ((u.tangent_rate hy).continuousAt.comp (f:=fun x=>(f x).2) hc.snd).add (h.paceD.continuousAt.mul ((l.slope _ hy).continuousAt.comp (f:=fun x=>(f x).2) hc.snd))
    have hq:ContinuousAt (fun x=>(g x).q) t:=by rw [show (fun x=>(g x).q)=fun _=>(g t).q from funext h.q];fun_prop
    have ha:=h.A.continuousAt
    have hh:=hg.left
    unfold J Flight.run off Bautin.Sky.dip Bautin.Sky.g
    fun_prop (disch:=positivity)
  have hb:0<J t:=by simpa [J,Lift.left,edited] using u.run_pos hy
  filter_upwards [h.route.continuousAt.eventually v.solved,hc.snd.eventually_mem (Ioi_mem_nhds hy),
    hr.eventually_mem (Ioi_mem_nhds hb)] with x he hy hh m z hm
  rw [h.fixed] at he
  rw [hm.toSun.upper_eq hm.pure hy he hm.up hm.zero]
  exact hh
theorem Track.avoid_up (h:Track g d a t) {u:Flight (g t)} (l:Lift u) (hp:Good (g t)) (ht:(g t).θ<0)
    (hr:0<r) (he:∀y,0<y → r*(1+y)≤(-1)*l.act d y)
    (hb:Before 1 false f g s t) (hs:s<t):False:=by
  obtain ⟨m,hz,hy⟩:=Duets.find_zero (hp.toSun.large ht)
  obtain ⟨x,⟨⟨m,z,w⟩,_⟩,hx,hh⟩:=((hb.near hs).and ((l.trend h (.inr rfl) hr he).and
    ((h.above (n:=1) (b:=false) l hy hz hp).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨v,hv⟩:=l.lee w.toSun (h.q x) (fun y hy=>by linarith only [hx y hy])
  let B:=w.toSun.bay w.pure w.up w.zero
  have hf:=Limit.simple_finite_fixed (fun a ha=>(w.pure a ha).ne') w.toSun.infinity
  apply no_lee B hf w.falls v
  apply (B.lip_at _ 0).mp
  rw [show FourCycles.launch m 0=m by simp [FourCycles.launch]]
  refine ⟨w.up,?_⟩
  rw [Lee.span_run,←evalu,w.zero,Prod.snd_zero,sub_zero,hv]
  exact hh _ _ w
theorem Track.no_circuit (h:Track g (wind (g t)) a t) (hp:Good (g t)) (ht:(g t).θ<0) (hk:κ (g t)<0)
    (hb:Before 1 false f g s t) (hs:s<t):¬circuit (model (g t)):=by
  intro hv
  rcases hp.toSun.emits hp.pure hv with ⟨⟨u⟩⟩|⟨⟨u⟩⟩
  · obtain ⟨l,r,hr,he⟩:=front u hp.toSun ht hk
    exact h.avoid_up l hp ht hr he hb hs
  obtain ⟨l,r,hr,he⟩:=back u hp.toSun ht hk
  have hu:=h.flipped hp.pos
  obtain ⟨x,⟨⟨m,z,w⟩,_⟩,hx⟩:=((hb.near hs).and (l.trend hu (.inl rfl) hr he)).exists
  have hz:(g x).θ<0:=by unfold Params.θ Params.k;rw [h.q,h.C];exact ht
  exact w.no_back_roof hz (l.roof (w.toSun.flip.large hz) (hu.q x) (hu.C x)
    (fun y hy=>by simpa only [one_mul] using hx y hy))
end Course
end Chambers.Ascend.Dune
