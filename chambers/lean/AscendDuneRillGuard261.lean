import AscendDuneRillHigh261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

def total (p:Params):=p.α+p.β
def H (p:Params):=p.R p.A
def L (p:Params) (y:ℝ):=p.C*y^2+p.t^2*((1+p.q)*(1-p.A)*y-p.q*p.A)
def Pi (p:Params) (y:ℝ):=(1+y)*L p y
def weight (i:Plane) (y:ℝ):=i.1*Real.exp (-i.2*y^2)
def floor (p:Params) (i:Plane) (y:ℝ):=(p.A-y)*((total p-weight i y)*y^2-Pi p y)+H p*y^2
def Guard (p:Params) (i:Plane):=∀y∈Icc (-1:ℝ) p.A,0≤floor p i y
variable {i:Plane}
theorem force' (h:Sun p) (hy:y≠0):p.R y=(p.A-y)*(total p-P p y)+H p:=by
  unfold total H
  rw [force h hy,start h];ring
theorem Pi_value (hy:y≠0):Pi p y=P p y*y^2:=by
  unfold Pi L P Rock.L
  field_simp
theorem floor_value (h:Sun p) (hy:y≠0):floor p i y=(p.R y-(p.A-y)*weight i y)*y^2:=by
  unfold floor
  rw [Pi_value hy,force' h hy];ring
theorem floor_zero (h:Sun p):0<floor p i 0:=by
  have ha:=h.pos
  have hq:=h.left
  have ht:0<p.t:=by unfold Params.t;positivity
  have he:floor p i 0=p.q*(p.t*p.A)^2:=by unfold floor Pi L;ring
  rw [he];positivity
theorem floor_end (p:Params) (i:Plane):floor p i p.A=H p*p.A^2:=by simp [floor]
theorem mass (hi:0< i.1) (y:ℝ):0<weight i y:=mul_pos hi (Real.exp_pos _)
theorem min_weight (hi:0≤ i.1) (hn:0≤ i.2) (y:ℝ):weight i y≤ i.1:=by
  exact mul_le_of_le_one_right hi (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (sq_nonneg _)))
theorem Guard.pos (h:Guard p i) (hi:0< i.1) (hp:Sun p) (hy:-1≤y) (ha:y<p.A) (hn:y≠0):0<p.R y:=by
  have ht:=h y ⟨hy,ha.le⟩
  rw [floor_value hp hn] at ht
  have hu:=nonneg_of_mul_nonneg_left ht (sq_pos_of_ne_zero hn)
  exact (mul_pos (sub_pos.mpr ha) (mass hi y)).trans_le (sub_nonneg.mp hu)
theorem Guard.entry (h:Guard p i) (hi:0< i.1) (hp:Sun p):Entry p:=by
  refine ⟨fun y hy hh=>h.pos hi hp (by linarith only [hy]) hh hy.ne',fun he=>?_⟩
  have hn:p.α=0:=by simp [Params.α,he]
  have hs:∀ᶠy in 𝓝[<] p.A,P p y+weight i y≤p.β:=by
    filter_upwards [Ioo_mem_nhdsLT hp.pos] with y hy
    have hh:=h y ⟨by linarith only [hy.1],hy.2.le⟩
    rw [floor_value hp hy.1.ne',force hp hy.1.ne',hn,zero_mul,sub_zero] at hh
    have hu:=nonneg_of_mul_nonneg_left hh (sq_pos_of_pos hy.1)
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hy.2)).mp
    linarith only [hu]
  have hc:ContinuousAt (fun y=>P p y+weight i y) p.A:=by
    apply (PD p hp.pos.ne').continuousAt.add
    unfold weight;fun_prop
  have hu:=le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hs
  rw [Stream.rise hp hp.pos.ne',hn]
  linarith only [hu,mass hi p.A]
theorem Guard.good (h:Guard p i) (hi:0< i.1) (k:Slim p):Good p:=
  k.bay (h.entry hi k.toSun) (fun y hy he=>h.pos hi k.toSun hy (he.trans k.pos) he.ne)
theorem Guard.more (h:Guard p i) (ht:0≤t):Guard (cool p t) i:=by
  intro y hy
  have hh:floor (cool p t) i y=floor p i y+t*y^2:=by
    unfold floor total H;rw [sum_up,force_up]
    change (p.A-y)*((p.α+p.β-weight i y)*y^2-Pi p y)+(p.R p.A+t)*y^2=_
    ring
  rw [hh];exact add_nonneg (h _ hy) (mul_nonneg ht (sq_nonneg _))

end Stream.Rill
end Chambers.Ascend.Dune
