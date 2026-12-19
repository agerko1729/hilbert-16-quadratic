import ZgladePush261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune.Glade
open FourCycles Confinement Restoration One.Stable
open Chambers.Affine
open Bautin (model)
open Bautin.Sky (Flight Roof)
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {v:Shelf.Site} {x y r t s:ℝ} {f:Coeff} {m:Plane}

namespace Spring
open Arch (walk jump star point port velocity hierarchy)
open Shelf (room)
open FourCycles.One (largeRadius)
local notation "idx"=>FourCycles.One.index

def level (p:Params) (s t:ℝ):=star p (walk p t)+s
def trail (p:Params) (s t:ℝ):=point p (walk p t) (level p s t)
def speed (p:Params) (s t:ℝ):=jump p (walk p t)+p.k*s/walk p t
structure Hill (p:Params):Prop extends Summit p where
  big:1/3<p.q
  move:room p p.A≠0

theorem above (h:Sun p):largeRadius p<p.A↔5<Focused.strength p:=by
  rw [Arch.radius h,div_lt_iff₀ h.bank];unfold Focused.strength
  constructor <;> intro he <;> linarith only [he]
namespace Hill
variable (h:Hill p)
include h

theorem travel (ht:t∈Ioc (0:ℝ) 1):largeRadius p<walk p t:=by
  have hA:largeRadius p≤p.A:=by
    rw [Arch.radius h.toSun,div_le_iff₀ h.toSun.bank]
    have hh:=h.high;unfold Focused.strength at hh;linarith only [hh]
  have hp:largeRadius p<port p:=(hierarchy h.toSun h.big).2
  unfold walk
  rcases lt_or_ge p.A (port p) with hd|hd
  · exact hA.trans_lt (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hd) ht.1))
  linarith only [hp,mul_le_mul_of_nonpos_left ht.2 (sub_nonpos.mpr hd)]

theorem higher (ht:t∈Icc (0:ℝ) 1):idx p<walk p t:=by
  rcases ht.1.eq_or_lt with rfl|hl
  · rw [Arch.walk_start];exact Arch.tall h.toSun h.angle h.away h.fair.ge
  exact (hierarchy h.toSun h.big).1.trans (h.travel ⟨hl,ht.2⟩)

theorem height (s:ℝ) (ht:t∈Ioc (0:ℝ) 1):5<Focused.strength (trail p s t):=
  (above (p:=trail p s t) (Arch.sun h.toSun (Arch.place h.toSun (Ioc_subset_Icc_self ht)))).mp (h.travel ht)

theorem gain (ht:t∈Ioc (0:ℝ) 1) (hs:0≤s):0<speed p s t:=by
  let hw:=Ioc_subset_Icc_self ht
  exact add_pos_of_pos_of_nonneg (Arch.jump_pos h.toSun h.angle (h.higher hw) (h.travel ht))
    (div_nonneg (mul_nonneg h.toSun.k_pos.le hs) (Arch.place h.toSun hw).le)

theorem score (s:ℝ) (ht:t∈Icc (0:ℝ) 1):
    Ascend.score (trail p s t)=(p.q*walk p t-p.k)*s:=by
  have hw:=Arch.place h.toSun ht
  have hg:Sun (trail p s t):=Arch.sun h.toSun hw
  rw [Arch.score_star hg (h.higher ht),show (trail p s t).β=level p s t from (Arch.zeros h.toSun hw).2]
  change (p.q*walk p t-p.k)*(star p (walk p t)+s-star p (walk p t))=_
  ring
theorem init (s:ℝ):codeP (trail p s 0)=step (codeP p) s:=by
  have he:star p p.A=p.β:=by
    have hu:=Arch.locus_start h.toSummit.rest h.angle h.fair
    rw [←(Arch.zeros (b:=star p p.A) h.toSun h.pos).2,←Arch.locus,hu]
  rw [trail,level,Arch.walk_start,he,Arch.recorded,←Arch.origin h.toSummit.rest,step_eq]
  simp only [Arch.chart];ring_nf
theorem start:trail p 0 0=p:=by
  unfold trail level;rw [add_zero,Arch.walk_start]
  exact Arch.locus_start h.toSummit.rest h.angle h.fair
theorem smooth (s:ℝ) (ht:t∈Icc (0:ℝ) 1):ContinuousAt (fun z:ℝ×ℝ=>codeP (trail p z.1 z.2)) (s,t):=by
  have ha:ContinuousAt (fun z:ℝ×ℝ=>walk p z.2) (s,t):=by unfold walk;fun_prop
  have hv:ContinuousAt (fun z:ℝ×ℝ=>star p (walk p z.2)) (s,t):=(Arch.starD h.toSun (h.higher ht)).continuousAt.comp (f:=fun z:ℝ×ℝ=>walk p z.2) (x:=(s,t)) ha
  simp only [trail,level,Arch.recorded,Arch.chart];fun_prop
theorem run (s:ℝ) (ht:t∈Ico (0:ℝ) 1):
    Course.Track (trail p s) (Arch.boost (trail p s t) (speed p s t)) (Arch.velocity p t) t:=by
  have hw:=Arch.place h.toSun (Ico_subset_Icc_self ht)
  have hh:=Arch.runs h.toSun h.move ht
  have hx:=h.higher (Ico_subset_Icc_self ht)
  have hn:room p (walk p t)≠0:=fun hv=>hh.track.ne (by
    change (Arch.line p t).direction.A=0
    rw [Shelf.step,show room (Arch.line p t) (Arch.line p t).A=0 from hv,zero_div])
  have hD:HasDerivAt (walk p) (Arch.velocity p t*(room p (walk p t)/(1+walk p t))) t:=by
    exact hh.track.A.congr_deriv (congrArg (fun y=>Arch.velocity p t*y) (Shelf.step (Arch.line p t)))

  have hB:HasDerivAt (level p s)
      (Arch.velocity p t*(p.k*(p.θ-level p s t)/(walk p t)+speed p s t)) t:=by
    apply (((Arch.starD h.toSun hx).comp t hD).add_const s).congr_deriv
    unfold level speed
    linear_combination Arch.velocity p t * Arch.impulse h.toSun hx
  exact (Arch.boosted h.toSun hw hh.track.pos hn hh.smooth hh.rate hD hB).track
end Hill
end Spring

end Chambers.Ascend.Dune.Glade
