import AscendDuneArchReturn261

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

theorem terminal_falls (hr:Rest p)(ht:p.θ<0)(hs:0≤Ascend.score p):Falling p (vertex p):=by
  have h₀:FourCycles.One.terminalTest p:=by
    right;right
    rw [div_le_iff₀ hr.away]
    rw [score_eq hr.toSun] at hs
    have hh:=nonneg_of_mul_nonneg_right hs (mul_pos hr.k_pos (sq_pos_of_pos (add_pos zero_lt_one hr.pos)))
    linarith only [hh]
  intro x hx
  by_contra! hn
  obtain ⟨_,_,_,hg,_,hP,hd⟩:=middle hx hn
  obtain ⟨_,_,d,he⟩:=FourCycles.Saddle.flights_of_return hr.range hg hP
  rw [he,Real.one_le_exp_iff,sub_nonneg] at hd
  exact ((Arch.rest hr ht).duration h₀ (d.paired hr.range)).not_ge hd

open FourCycles FourCycles.Confinement FourCycles.Restoration FourCycles.One.Stable

theorem positive_nurture (h:Good (param v)) (ht:(param v).θ<0) (hs:0<Ascend.score (param v))
    (hv:v.2.2.2=0) (hc:¬circuit (model (param v))) (hk:Touch 1 false f v)
    (hl:LowerHard (param v)):Nurture 1 false v:=by
  have hr:=h.sheet hv
  have hm:=h.simple hr.pole hc (fun _ hx=>(terminal_falls hr ht hs.le _ hx).ne) hl
  have h₁:=hk.size h (m:=vertex (param v)) h.pos hm
  have hp:0<Hopf.first (model (param v)) (vertex (param v)) :=
    pos_of_mul_pos_right (hr.first.trans_gt (mul_pos hr.pos hs)) (pow_nonneg hr.freq_pos.le 3)
  obtain ⟨R,hR,hn⟩:=Hopf.cubic hm.zero hm.trace hm.positive hp.ne'
  have hf:= (hm.upper hR).and (hn 1 zero_lt_one)
  obtain ⟨a,ha,hu,hz,_⟩ := Shelf.branch (b:=vertex (param v)) h.left h.pos hr.zero hr.positive
  obtain ⟨w,S,hh,hy⟩:=hk.pontoon h hc (by
    exact Channel.shelter h hl hk)
  have he:=h.toSun.upper_eq h.pure (m:=vertex (param v)) h.pos hr.zero hh.upper hh.zero
  rw [he,←ha] at hh hy
  rw [←ha] at hf hp
  filter_upwards [hh.around hu hy,hz,((Shelf.works h.left).prodMk hu.continuousAt).eventually hf]
    with w hd he hk ht
  have hb:=hd he
  rw [←Shelf.height_form,←height_eq hb.toSun.range] at ht
  have hu:=hb.toGood.heat hb.upper hb.zero ht
  have he:=(evalu ..).symm.trans hb.zero
  have hw:=(trace ..).symm.trans_gt hu
  obtain ⟨⟨ht,hl⟩,hs⟩:=hk
  have hn:=(hs he).1 (mul_pos hw hp)
  have hc:=hl he hw.ne' (by rw [hn];simp)
  rw [hn,encard_empty,add_zero,model_field,model_field,h₁.1,hb.top.only hb.toGood hb.upper hb.zero] at ht
  obtain ⟨x,hx⟩:=hb.cross hu
  have hy:=strong_orbit hx.periodic hx.zero (horiz _) hu.ne' hx.surrounds
  have ha:=Set.one_le_encard_iff_nonempty.mpr ⟨_,hy⟩
  have he:=le_antisymm (ht.trans h₁.2) ha
  obtain ⟨z,hz,hz'⟩:=hb.rear
  refine ⟨_,z,⟨hb.toSun,hc,hb.pure,hb.upper,hb.zero,hz,hz',?_⟩,hu,hb.toGood.back hz' hz⟩
  unfold sizes
  rw [model_field,hb.top.only hb.toGood hb.upper hb.zero,he]

theorem Near.power (h:Near f p) (hs:0<Ascend.score p):Nurture 1 false (codeP p):=by
  exact positive_nurture (by simpa using h.toGood) (by simpa using h.angle)
    (by simpa) h.toWeak.rest.level (by simpa using h.safe) h.touch (by simpa using h.drag.lower)
end Arch

end Chambers.Ascend.Dune
