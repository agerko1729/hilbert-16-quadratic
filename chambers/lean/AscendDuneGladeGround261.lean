import AscendDuneGladeGauge261
import AscendDuneGladeRate261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Dune.Stream (lo D₁ E₁)
local notation "Φ"=>Stream.P
open Stream.Rill (total)
variable {P:Positive.Profile}

def minimum (p:Params):= -p.θ*(4*p.k/p.q^2)
def rate (p:Params) (x:ℝ):=x^3*Confinement.slope p x+p.γ*((x-p.A)*(1+x))^2
def Reserve (p:Params):=0≤p.α∧minimum p≤Gap p∧Screen p
def Ground (p:Params) (m:Plane):=p.field.eval m=0∧0<m.2∧m.2≤p.A∧rate p m.2≤0
theorem reserve (h:Rail p P):Reserve p:=by
  have hq:=h.left
  have hu:=neg_pos.mpr h.theta
  obtain ⟨s⟩:=h.flight
  have ha:0≤p.α:=(One.sink_residue h.repr h.sink).le
  have hv:=One.scaleRatio_eq h.repr
  rw [←h.repr.A,h.repr.u_eq] at hv
  change Gap p= -p.θ*(One.Pi P-1) at hv
  have hw:1+4*p.k/p.q^2<One.Pi P:=by
    convert (One.sink_occupation h.repr h.sink s).1 using 1
    unfold Positive.Profile.cutoff Positive.Profile.k
    rw [h.repr.q];field_simp;unfold Params.k;ring
  exact ⟨ha,hv.symm ▸ mul_le_mul_of_nonneg_left (by linarith only [hw]) hu.le,fun _ hy=>(pressure h hy).le⟩
theorem ground (h:Rail p P) (w:Sun p) (hz:p.field.eval m=0) (hy:0<m.2) (ht:p.field.trace m<0):Ground p m:=by
  have hh:=station w hz
  rw [hh.2.2.2.2,Params.h,div_neg_iff] at ht
  have hd: (m.2-p.A)*(1+m.2)<0:=(ht.resolve_left (fun a=>hy.not_gt a.2)).1
  have hv:=sub_neg.mp (neg_of_mul_neg_left hd (add_pos zero_lt_one hy).le)
  exact ⟨hz,hy,hv.le,by unfold rate;linarith only [strong_gap h ⟨hy,hv⟩ hh.2.2.1]⟩

structure BasePoint (p:Params) (m:Plane):Prop extends Sun p where
  angle:p.θ<0
  box:Reserve p
  base:Ground p m
namespace BasePoint
variable (h:BasePoint p m)
include h
theorem large:LargerSide p:=h.toSun.large h.angle
theorem balanced:0<Gap p:=by
  have hk:=h.toSun.k_pos
  have hq:=h.left
  have ht:=neg_pos.mpr h.angle
  exact (show 0<minimum p by unfold minimum;positivity).trans_le h.box.2.1
theorem beta:0<p.β:=(div_nonneg h.box.1 h.pos.le).trans_lt (sub_pos.mp h.balanced)
theorem shape:∃b,Cold p b:=by
  have ha: p.R p.A≤0:=by rw [Stream.start h.toSun];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.box.1) (add_pos zero_lt_one h.pos).le
  apply Duets.cold h.large ha h.beta
  unfold Positive.correction
  have hu: p.α<p.β*p.A:=(div_lt_iff₀ h.pos).mp (sub_pos.mp h.balanced)
  linarith only [hu,mul_neg_of_neg_of_pos h.angle h.pos]
theorem pole (ha:p.R p.A=0):p.α=0:=by rw [Stream.start h.toSun] at ha;exact neg_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (add_pos zero_lt_one h.pos).ne')
theorem early (hy:m.2<p.A):Confinement.slope p m.2<0:=by
  have hm:=h.base.2.1
  have hq:=h.left
  have hf:0<p.γ:=by unfold Params.γ Params.t;positivity
  have hh:=h.base.2.2.2
  unfold rate at hh
  apply neg_of_mul_neg_right (a:=m.2^3) _ (by positivity)
  linarith only [hh,mul_pos hf (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hy.ne) (add_pos zero_lt_one hm).ne'))]
theorem positive:0<p.field.det m:=by
  have he:=station h.toSun h.base.1
  rw [he.2.2.2.1]
  apply mul_pos_of_neg_of_neg (neg_neg_of_pos h.base.2.1)
  rcases h.base.2.2.1.eq_or_lt with hh|hh
  · rw [hh];exact h.box.2.2.vertex h.toSun h.angle h.beta (h.pole (hh ▸ he.2.2.1))
  exact h.early hh
theorem weak (ha:p.α=0):m.2=p.A:=by
  apply h.base.2.2.1.eq_of_not_lt
  intro hy
  have he:=station h.toSun h.base.1
  have hg:IsLocalMin p.R m.2:=by
    filter_upwards [Ioo_mem_nhds h.base.2.1 hy] with y hh
    have hu:=h.box.2.2 y hh.1
    rw [total,ha,zero_add] at hu
    rw [he.2.2.1,Stream.force h.toSun hh.1.ne',ha,zero_mul,sub_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh.2.le) (sub_nonpos.mpr hu)
  exact (h.early hy).ne ((Confinement.slope_deriv p he.1).deriv.symm.trans hg.deriv_eq_zero)
theorem clear:ChamberFlightGap.Clear true p m:=by
  intro z _ hz he
  have hr:=station h.toSun he
  have ha:z.2=p.A:=le_antisymm (le_of_not_gt fun hh=>(h.box.2.2.clear h.toSun h.angle h.beta h.box.1 hh).ne hr.2.2.1) hz
  have hm:=h.weak (h.pole (ha ▸ hr.2.2.1))
  exact Prod.ext (by rw [hr.2.1,(station h.toSun h.base.1).2.1,ha,hm]) (ha.trans hm.symm)
end BasePoint
end Glade

end Chambers.Ascend.Dune
