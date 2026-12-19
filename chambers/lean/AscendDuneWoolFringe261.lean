import AscendDuneArchCup261
import AscendShelfShort261
import AscendShelfGrid261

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

namespace Wool


theorem cut (h:Hook f p x): (1+2*idx p)^2≤secondRoot p:=by
  obtain ⟨_,_,_,hg,_,hP,hd⟩:=middle h.edge h.flat.ge
  obtain ⟨_,_,d,he⟩:=FourCycles.Saddle.flights_of_return h.range hg hP
  rw [he,Real.one_le_exp_iff,sub_nonneg] at hd
  have h₀:Ascend.height p (Ascend.base p)=0:=(height_eq h.range).symm.trans h.toWeak.rest.flat
  obtain ⟨b,hb,_,hS⟩:=pole_roots (h.toSun.large h.angle) h₀ h.away
  rw [←hS,←FourCycles.One.cutoff_eq hb]
  by_contra! hn
  let z:=FourCycles.Positive.Flights.of_saddle (d.paired h.range)
  exact hd.not_gt ((z.wings hb).smooth_duration z.common (b.smooth_inc hn.le))

def Fringe (f:Coeff):Set Shelf.Site:={v|1/3<(param v).q∧(param v).A<largeRadius (param v)∧∃x,Hook f (param v) x}

theorem held (h:v∈closure (Fringe f)) (hq:0<v.1.1):0<v.2.1:=by
  obtain ⟨z,hz,ht⟩:=mem_closure_iff_seq_limit.mp h
  have hi n:Rest (param (z n)):=((hz n).2.2.choose_spec).toWeak.rest
  have hu:0≤v.2.1:=ge_of_tendsto ht.snd_nhds.fst_nhds (Eventually.of_forall fun n=>(hi n).pos.le)
  apply hu.lt_of_ne'
  intro he
  have hc:ContinuousAt (fun w=>Shelf.check (param w)) v:=by
    simp only [Shelf.check,Shelf.form,Params.t];fun_prop (disch:=positivity)
  have hh:0≤Shelf.check (param v):=by
    apply ge_of_tendsto (hc.tendsto.comp ht)
    refine Eventually.of_forall (fun n=>?_)
    change 0≤Shelf.check (param (z n))
    rw [Shelf.check,←(hi n).sq]; exact sq_nonneg _
  rw [Shelf.check,show (param v).A=0 from he,mul_zero,zero_sub] at hh
  have hu:0<(param v).t:=by simp only [Params.t,Shelf.form];positivity
  exact (neg_neg_of_pos (sq_pos_of_pos hu)).not_ge hh

theorem frame (h:v∈closure (Fringe f)) (hp:Sun (param v)) (hv:(param v).θ<0):
    Shelf.Frame (param v) ∧ Ascend.height (param v) (Ascend.base (param v))=0:=by
  obtain ⟨z,hz,ht⟩:=mem_closure_iff_seq_limit.mp h
  have hi n:=((hz n).2.2.choose_spec)
  have hq:0<v.1.1:=hp.left
  have hk:0<1-v.1.1:=hp.k_pos
  have ha:0<v.2.1:=hp.pos
  have he:ContinuousAt (fun w=>secondRoot (param w)) v:=by
    unfold secondRoot
    apply continuousAt_const.fun_add
    refine ContinuousAt.div ?_ ?_ (neg_pos.mpr hv).ne'
    · simp only [Shelf.form,Params.β,Params.R,Params.xNull];fun_prop (disch:=positivity)
    simp only [Shelf.form,Params.θ,Params.k];fun_prop (disch:=positivity)
  have hw:ContinuousAt (fun w=>(1+2*idx (param w))^2) v:=by
    simp only [Shelf.form,FourCycles.One.index,Params.k];fun_prop (disch:=positivity)
  have hu:ContinuousAt (fun w=>Focused.strength (param w)) v:=by simp only [Focused.strength,Shelf.form];fun_prop
  have hcut:=le_of_tendsto_of_tendsto (hw.tendsto.comp ht) (he.tendsto.comp ht) (Eventually.of_forall fun n=>cut (hi n))
  have hb n:Side (param (z n)):=⟨(hz n).1,(hz n).2.1⟩
  have hsize:=le_of_tendsto (hu.tendsto.comp ht) (Eventually.of_forall fun n=>((hb n).strength (hi n).toSun).le)
  have hH:∀n,(z n).2.2.2=0:=by intro n;simpa using (hi n).toWeak.rest.level
  refine ⟨⟨hp.large hv,hcut,hsize,?_⟩,(Shelf.height_form _).trans (tendsto_nhds_unique ht.snd_nhds.snd_nhds.snd_nhds (by simp [hH]))⟩
  intro y hy
  have hc:ContinuousAt (fun w=>(param w).R y) v:=by
    have hY:0<y:=hy.1
    simp only [Shelf.form,Params.R,Params.xNull];fun_prop (disch:=positivity)
  apply ge_of_tendsto (hc.tendsto.comp ht)
  filter_upwards [ht.snd_nhds.fst_nhds.eventually (Ioi_mem_nhds hy.2)] with n hn
  apply le_of_not_gt
  intro hm
  exact (Dune.fall (hi n).pure hy.1 hn hm.le).ne (hi n).toWeak.rest.flat
end Wool
end Arch

end Chambers.Ascend.Dune
