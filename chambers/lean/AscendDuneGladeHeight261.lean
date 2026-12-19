import AscendDuneGladeGuard261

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

def limitP (p:Params):=(D₁ p)^2/(4*E₁ p)
def highGap (p:Params):=3*(-p.θ)+minimum p+(1+p.A)*limitP p/p.A
theorem upperP (h:Sun p) (hy:y∈Ico (-1:ℝ) 0):Φ p y≤limitP p:=by
  have hd:=Stream.E_pos h
  have hv:0≤limitP p:=by unfold limitP;positivity
  have hh:Rock.L p y=p.C+D₁ p/y-E₁ p/y^2:=by
    unfold Rock.L D₁ E₁
    have he:=hy.2.ne
    field_simp;ring
  have he:limitP p-(D₁ p/y-E₁ p/y^2)=(D₁ p-2*E₁ p/y)^2/(4*E₁ p):=by
    have he:=hy.2.ne
    unfold limitP;field_simp;ring
  have hx:Rock.L p y≤limitP p:=by
    rw [hh];linarith only [h.down,he,div_nonneg (sq_nonneg (D₁ p-2*E₁ p/y)) (show 0≤4*E₁ p by positivity)]
  exact (mul_le_mul_of_nonneg_left hx (by linarith only [hy.1])).trans (mul_le_of_le_one_left hv (by linarith only [hy.2]))
theorem BasePoint.ample (h:BasePoint p m) (hb:b<1) (hi:highGap p≤Gap p):
    Free b p∧¬Nonempty (Bautin.Sky.Flight p.flipped):=by
  have ha:=h.pos
  have ht:=buffer_pos h.toSun h.angle
  have he:0≤limitP p:=by have:=Stream.E_pos h.toSun;unfold limitP;positivity
  have hq:0<minimum p:=pos_of_mul_pos_right ht h.pos.le
  have hu:0≤(1+p.A)*limitP p/p.A:=by positivity
  unfold highGap at hi
  obtain ⟨P,hP⟩:=h.shape
  refine ⟨?_,sheer h.toSun hP (by linarith only [hi,hq,hu])⟩
  have hg:buffer p+(1+p.A)*limitP p≤p.A*Gap p:=by
    have hL: (1+p.A)*limitP p/p.A≤Gap p-minimum p:=by linarith only [hi,h.angle]
    unfold buffer;linarith only [(div_le_iff₀ ha).mp hL]
  intro y hy
  rw [net_force h.toSun hy.2.ne]
  have ho:0<total p:=add_pos_of_nonneg_of_pos h.box.1 h.beta
  have hw:=mul_le_mul_of_nonneg_left (upperP h.toSun hy) (sub_nonneg.mpr (hy.2.trans ha).le)
  linarith only [hw,hg,mul_lt_mul_of_pos_right hb ht,mul_nonpos_of_nonpos_of_nonneg hy.2.le ho.le,
    mul_le_mul_of_nonneg_right hy.1 he]
theorem BasePoint.inner (h:BasePoint p m) (hb:b<1) (hi:0≤Stream.hi p):Free b p:=by
  have hc:=buffer_pos h.toSun h.angle
  have hh:buffer p≤p.A*Gap p:=mul_le_mul_of_nonneg_left h.box.2.1 h.pos.le
  have ho:0<total p:=add_pos_of_nonneg_of_pos h.box.1 h.beta
  intro y hy
  rw [net_force h.toSun hy.2.ne]
  have hv:Φ p y≤0:=mul_nonpos_of_nonneg_of_nonpos (by linarith only [hy.1])
    ((Stream.rear h.toSun hi hy.2).trans h.angle.le)
  linarith only [hh,mul_lt_mul_of_pos_right hb hc,mul_nonpos_of_nonpos_of_nonneg hy.2.le ho.le,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hy.2.trans h.pos).le) hv]
theorem BasePoint.center (h:BasePoint p m) (hv:p.α=0) (hx:Cross p m x) (hd:deriv (Δ p m) x=0):
    0<Stream.hi p:=by
  obtain ⟨_,hs,hq⟩:=h.short hv hx hd.ge
  unfold Stream.hi Params.k Focused.strength at *
  have he:0<(3*p.q-1)*(1+p.A):=mul_pos (by linarith only [hq]) (add_pos zero_lt_one h.pos)
  linarith only [he,hs]

end Glade

end Chambers.Ascend.Dune
