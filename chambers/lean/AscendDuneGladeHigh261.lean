import AscendDuneGladeSummit261
import AscendDuneSqueezeStart261
import AscendDuetScale261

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

open Arch.Arc.Loom (Wall.gain)
open Arch.Arc.Loom.Boom.Splash.Squeeze (match_slope slow)
open Bautin.Sky (res railB)
variable {P:Positive.Profile}

theorem pale (w:Sun p) (h:Cold p P) (hu:4≤One.Pi P):¬Nonempty (Bautin.Sky.Flight p.flipped):=by
  have he:P.ρ≤p.A:=by have hv:=h.shift;unfold Positive.Profile.d at hv;rw [h.repr.A] at hv;linarith only [hv]
  have hf:4*p.A≤P.ρ*P.S:=by rwa [One.Pi,h.repr.A,le_div_iff₀ w.pos] at hu
  have hs:4≤P.S:=le_of_mul_le_mul_right (a:=p.A) (by linarith only [hf,mul_le_mul_of_nonneg_right he P.S_pos.le]) w.pos
  let k:=h.toLargerSide
  obtain ⟨hb,hb',_,hj,ht⟩:=Duets.bounds k
  have hB:0<Duets.B p:=by linarith only [hb]
  have hr:0<Duets.B p*P.ρ*P.S-p.A*Duets.J p*1:=by
    linarith only [mul_le_mul_of_nonneg_left hf hB.le,mul_lt_mul_of_pos_right hb w.pos,mul_lt_mul_of_pos_left hj w.pos]
  have hl:2*(1-p.A)*1-Duets.B p*(P.S-P.ρ)<0:=by
    linarith only [mul_le_mul_of_nonneg_left he hB.le,mul_lt_mul_of_pos_right hb' w.pos,
      mul_le_mul_of_nonneg_left hs hB.le,hb,w.pos]
  have hx:=Duets.horizontal k h.repr 1
  rw [Duets.eq_one k] at hx
  rintro ⟨u⟩
  have hg:Arch.Arc.Loom.Wall.gain p (Bautin.Sky.slope u.b)<0:=by
    rw [match_slope w.flip u]
    change res p (Bautin.Sky.Press.north p) 0 * railB p (Bautin.Sky.Press.north p)<0
    rw [hx.1,hx.2]
    exact mul_neg_of_pos_of_neg (mul_pos ht hr) (mul_neg_of_pos_of_neg ht hl)
  have hv:=(Arch.Arc.Loom.Wall.nonpos u).1
  rw [Arch.Arc.Loom.Wall.flip k] at hv
  exact hv.not_gt (div_pos (neg_pos.mpr hg) (pow_pos w.pos _))

theorem sheer (w:Sun p) (h:Cold p P) (hs:3*(-p.θ)≤Gap p):¬Nonempty (Bautin.Sky.Flight p.flipped):=by
  apply pale w h
  have hv:=One.scaleRatio_eq h.repr
  rw [←h.repr.A,h.repr.u_eq] at hv
  change Gap p= -p.θ*(One.Pi P-1) at hv
  apply le_of_mul_le_mul_left _ (neg_pos.mpr h.theta)
  linarith only [hs,hv]
theorem wide (h:Rail p P) (ha:5<p.A) (hk:5<p.k*p.A):4≤One.Pi P:=by
  have hq:=h.left
  have he:One.threshold p≤p.p:=by
    unfold One.threshold Params.p Params.k
    apply (le_div_iff₀ (add_pos zero_lt_one h.pos)).mpr
    linarith only [ha,hq,mul_pos hq h.pos]
  obtain ⟨v⟩:=h.flight
  obtain ⟨hr,hp⟩:=(One.sink_occupation h.repr h.sink v).2.2.2 (.inr he)
  have hu:0<p.q*p.A-p.k:=by linarith only [(div_lt_iff₀ hq).mp hr]
  have hv:0<p.k:=sub_pos.mpr h.right
  have hw:One.level p=(p.q*p.A-p.k)/(p.k*(1+p.A)^2):=by
    unfold One.level Params.p;field_simp;unfold Params.k;ring
  have hn:3<1/One.level p:=by
    rw [hw,one_div_div,lt_div_iff₀ hu]
    linarith only [mul_lt_mul_of_pos_right hk h.pos,hk,hv,mul_lt_mul_of_pos_right h.right h.pos,ha]
  linarith only [hn,hp]

end Glade

end Chambers.Ascend.Dune
