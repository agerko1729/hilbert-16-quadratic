import AscendDuneLoomSeam261
import AscendDuneLoomPress261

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

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Wall
open Bautin.Sky (slope first_sign dual_rail first_weight res_expand)

variable {a:ℝ} {s:ℝ→Plane} {u:Flight p}
local notation "pole" => Bautin.Sky.dip
local notation "N" => Bautin.Sky.slope

open Joint (Maps)
variable {J:Maps} {D:Point→ℝ} {β:Point}

variable {d:Base} {F:ℝ→Params} {r:ℝ}

open Bautin.Sky (Lee)
open Bautin.Sky.Pull (edited)
theorem above (h:Track g d a t) {u:Flight (g t)} (l:Lift u) (hz:0<m.2)
    (he:(g t).field.eval m=0) (hg:Good (g t)) :
    ∀ᶠx in 𝓝 t,∀m:Plane,Still (g x) m →
      0<Flight.run (g x) (l.left (Course.pace g d t x) m.2) m.2:=by
  obtain ⟨v⟩:=Load.thread hg.toSun hz he ((determinant ..).trans_gt (hg.pure _ ((evalu ..).symm.trans he)))
  let f:=fun x=>v.mark (Ascend.base (g x))
  have h₀:f t=m:=v.point
  have hy:0<(f t).2:=by rwa [h₀]
  have hc:ContinuousAt f t:=v.smooth.continuousAt.comp (f:=fun x=>Ascend.base (g x)) h.route.continuousAt
  let J:=fun x=>Flight.run (g x) (l.left (Course.pace g d t x) (f x).2) (f x).2
  have hr:ContinuousAt J t:=by
    have hm:ContinuousAt (fun x=>l.left (Course.pace g d t x) (f x).2) t:=
      ((u.tangent_rate hy).continuousAt.comp (f:=fun x=>(f x).2) hc.snd).add (h.paceD.continuousAt.mul ((l.slope _ hy).continuousAt.comp (f:=fun x=>(f x).2) hc.snd))
    have hq:ContinuousAt (fun x=>(g x).q) t:=by rw [show (fun x=>(g x).q)=fun _=>(g t).q from funext h.q];fun_prop
    have ha:=h.A.continuousAt
    have hh:=hg.left
    unfold J Flight.run off Bautin.Sky.dip Bautin.Sky.g
    fun_prop (disch:=positivity)
  have hb:0<J t:=by simpa [J,Lift.left,edited] using u.run_pos hy
  filter_upwards [h.route.continuousAt.eventually v.solved,hc.snd.eventually_mem (Ioi_mem_nhds hy),
    hr.eventually_mem (Ioi_mem_nhds hb)] with x he hy hh m hm
  rw [h.fixed] at he
  rw [hm.toSun.upper_eq hm.pure hy he hm.upper hm.zero]
  exact hh

theorem active (h:Track g d a t) {u:Flight (g t)} (l:Lift u) (hp:Good (g t)) (ht:(g t).θ<0)
    (hr:0<r) (he:∀y,0<y → r*(1+y)≤(-1)*l.act d y)
    (hh:∃ᶠx in 𝓝[<] t,∃m,Still (g x) m ∧ Descends (g x) m):False:=by
  obtain ⟨m,hz,hy⟩:=Duets.find_zero (hp.toSun.large ht)
  obtain ⟨x,⟨m,w,hw⟩,hx,hh⟩:=(hh.and_eventually ((l.trend h (.inr rfl) hr he).and
    ((above h l hy hz hp).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨v,hv⟩:=l.lee w.toSun (h.q x) (fun y hy=>by linarith only [hx y hy])
  let B:=w.toSun.bay w.pure w.upper w.zero
  have hf:=Limit.simple_finite_fixed (fun a ha=>(w.pure a ha).ne') w.toSun.infinity
  apply no_lee B hf hw v
  apply (B.lip_at _ 0).mp
  rw [show FourCycles.launch m 0=m by simp [FourCycles.launch]]
  refine ⟨w.upper,?_⟩
  rw [Lee.span_run,←evalu,w.zero,Prod.snd_zero,sub_zero,hv]
  exact hh _ w

theorem empty (h:Good p) (ht:p.θ<0) (he:Top p):¬Nonempty (Roof p.flipped):=by
  rintro ⟨u⟩
  obtain ⟨z,hz,hh⟩:=h.back_well ht
  have hf:=hz.region.finite_fixed ((h.toSun.large ht).pure_back h.pure)
  obtain ⟨x,hx⟩:=hz.roof_cycle hh u hf (hz.roof_mark hh u hf)
  let a:=p.flipped.flipConjugacy h.toSun.flip.pos.ne'
  have hp:=a.periodic hx.periodic
  change p.flipped.flipped.field.PeriodicOrbit (p.flipped.flipPoint '' _) at hp
  rw [p.flipped_flipped h.pos.ne'] at hp
  have hm:=he hp (mem_image_of_mem _ hx.launch_mem)
  have ht:(p.flipped.flipPoint (launch z x)).2<0:=by
    have hu:=div_neg_of_neg_of_pos (neg_neg_of_pos hx.pos) h.toSun.flip.pos
    simpa [Params.flipPoint,launch] using hu
  exact ht.not_gt hm

theorem passive (h:Track g d a t) (u:Flight (g t).flipped) (hw:LargerSide (g t))
    (he:Opens (g t) d) (hh:∃ᶠx in 𝓝[<] t,Good (g x) ∧ Top (g x)):False:=by
  obtain ⟨l,r,hr,hL⟩:=pressed u hw he
  have hv:=h.flipped hw.pos
  have hT:=l.trend hv (s:=1) (.inl rfl) hr (fun y hy=>by simpa using hL y hy)
  obtain ⟨x,⟨hg,hp⟩,hx⟩:=(hh.and_eventually hT).exists
  have hz:(g x).θ<0:=by unfold Params.θ Params.k;rw [h.q,h.C];exact hw.theta
  exact empty hg hz hp (l.roof (hg.toSun.flip.large hz) (hv.q x) (hv.C x)
    (fun y hy=>by simpa only [one_mul] using hx y hy))
end Wall
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
