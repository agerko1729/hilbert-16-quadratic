import AscendDuneCourseEntry261
import AscendDuneCourseGuard261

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

open Channel (Drag Hitch Lane)
local notation "turn" => Channel.turn
local notation "duration" => Channel.duration
open MotionEnds (Before)
local notation "I" => Ioo (0:ℝ) 1

theorem height_nn (h:Sun c) (hk:Touch n false f (codeP c)):0≤c.R c.A:=by
  by_contra! hn
  have he:(codeP c).2.2.2<0:=(height_eq h.range).symm.trans_lt hn
  have hr:ContinuousAt (fun v:Shelf.Site=>v.2.2.2) (codeP c):=by fun_prop
  obtain ⟨v,⟨m,z,h⟩,hv⟩:=(hk.rig.and_eventually (hr.eventually_mem (Iio_mem_nhds he))).exists
  have hu:=height_pos h
  rw [height_eq h.toSun.range,Shelf.height_form] at hu
  exact hu.not_gt hv
theorem Path.proper (h:Path p g) (hp:Sun p) (hg:p.θ<0) (ht:t∈I)
    (hh:Before n false f g s t) (hs:s<t) (hl:lo (g t)≤0):Good (g t):=by
  have hu:=h.sun hp ht.1
  have hb:=h.low hp hg ht hh hs
  have hw:=height_nn hu (hh.touch hs (h.tracks _ ht).code)
  have hL:Lane (g t):=⟨hu,(h.angle _).trans_lt hg,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (add_pos zero_lt_one hu.pos).le,hb⟩
  have hy (y:ℝ) (hy:0<y) (hv:y<(g t).A):0<(g t).R y:=by
    rcases le_or_gt ((1+(g t).q)*y) ((g t).q*(g t).A) with he|he
    · exact minor hL hy hv he
    rw [h.q,h.atA] at he
    exact h.high hp hg ht hh hs hy (hv.trans_eq (h.atA _)) he
  exact hL.bay ⟨hy,fun he=>slope_neg hL hl he (fun _ hv=>(hy _ hv.1 hv.2).le)⟩
    (hL.rear (Stream.tight hu ((h.atA _).trans_le ht.2.le)))

theorem viable (h:Sun c) (hu:Good (turn c (duration c))) (ht:t∈Icc 0 (duration c)):
    Stream.Entry (turn c t):=by
  let w:=turn c (duration c)
  have he:Rest w:=hu.rest (Channel.arrives h)
  refine ⟨?_,?_⟩
  · intro y hy hv
    have hr:0<w.R y:=lt_of_not_ge fun hh=>(fall hu.pure hy hv hh).ne he.flat
    simp only [w,Channel.impact] at hr ⊢
    linarith only [hr,mul_le_mul_of_nonneg_right ht.2 hy.le]
  intro hs
  have hv:t=duration c:=ht.2.eq_or_lt.resolve_right fun hh=>(Channel.active h hh).ne' hs
  subst t
  have hr:=he.positive
  rw [(station hu.toSun he.zero).2.2.2.1] at hr
  exact neg_of_mul_pos_right hr (neg_nonpos.mpr h.pos.le)
theorem Track.viable (h:Track g d a t) (hg:Good (g t)) (he:(g t).R (g t).A=0):
    ∀ᶠr in 𝓝 t,Good (turn (g r) (duration (g r))):=by
  let w:=fun r=>codeP (turn (g r) (duration (g r)))
  have h₀:w t=codeP (g t):=by simp [w,Channel.duration,he]
  have hA:=h.A.continuousAt
  have hE:=h.e.continuousAt
  have hJ:=h.j.continuousAt
  have hq:ContinuousAt (fun r=>(g r).q) t:=h.code.fst.fst
  have hC:ContinuousAt (fun r=>(g r).C) t:=h.code.fst.snd
  have hm:=hg.pos
  have hl:=hg.left
  have hw:ContinuousAt w t:=by
    simp only [w,Shelf.code,Channel.turn,Channel.duration,Ascend.height,Ascend.base,Ascend.ceiling,Params.t,Params.R,Params.xNull]
    fun_prop (disch:=positivity)
  have hh:Good (param (w t)):=by rwa [h₀,Shelf.recover]
  simpa only [w,Shelf.recover] using hw.eventually hh.near
end Course
end Chambers.Ascend.Dune
