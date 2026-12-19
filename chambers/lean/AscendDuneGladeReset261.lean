import AscendDuneGladeScale261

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
open Stream.Rill (total)
variable {i:Angle} {w:Plane} {M:ℝ}

def reset (p:Params) (t:ℝ):Angle:=((-t,p.k*p.C/(1+t)),p.A)
def stopQ (p:Params):= -min p.q (min (1/3) (1/(1+p.A)))
theorem start_stopQ (w:Sun p): -p.q≤stopQ p∧stopQ p<0:=by
  unfold stopQ
  have ha:=w.pos
  have hq:=w.left
  exact ⟨neg_le_neg (min_le_left _ _),neg_neg_of_pos (by positivity)⟩
theorem reset_start (w:Sun p):reset p (-p.q)=angles p:=by
  have he:1+ -p.q=p.k:=rfl
  simp only [reset,angles,neg_neg,he,mul_div_cancel_left₀ _ w.k_pos.ne']
theorem small_shift (w:Sun p) (h:Sun c) (hq:c.q≤p.q) (hC:c.k*c.C=p.k*p.C):c.k*c.θ≤p.k*p.θ:=by
  have hh (p:Params) (h:Sun p):4*p.k*(p.θ-p.C)=1-p.t^2:=by
    have hu:4*p.k*(p.θ-p.C)=4*(p.q*(1+p.q)*p.t^2):=by linarith only [Stream.angle h]
    rw [hu]
    have ha:=h.left
    unfold Params.t;field_simp;ring
  have ht:0<p.t:=by have ha:=w.left;unfold Params.t;positivity
  have he:p.t≤c.t:=by unfold Params.t;have ha:=h.left;gcongr
  linarith only [hh p w,hh c h,hC,mul_self_le_mul_self ht.le he]
theorem resetting (w:Sun p) (hθ:p.θ<0) (ht:t∈Icc (-p.q) (stopQ p)):
    ContinuousAt (reset p) t∧Sun (axis (reset p t))∧(axis (reset p t)).θ<0:=by
  let c:=axis (reset p t)
  have hq:0<c.q:=neg_pos.mpr (ht.2.trans_lt (start_stopQ w).2)
  have hh:c.q≤p.q:=by change -t≤p.q;linarith only [ht.1]
  have hp:0<1+t:=by linarith only [w.right,ht.1]
  have hC:c.k*c.C=p.k*p.C:=by
    change (1- -t)*(p.k*p.C/(1+t))=_
    rw [sub_neg_eq_add,mul_div_cancel₀ _ hp.ne']
  have hw:Sun c:=⟨w.pos,hq,hh.trans_lt w.right,div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg w.k_pos w.down) hp,
    by linarith only [hC,w.gap]⟩
  refine ⟨by unfold reset;fun_prop (disch:=positivity),hw,?_⟩
  exact neg_of_mul_neg_right ((small_shift w hw hh hC).trans_lt (mul_neg_of_pos_of_neg w.k_pos hθ)) hw.k_pos.le
theorem no_reset (w:Sun p) (h:Pin f c m x) (he:angles c=reset p (stopQ p)):False:=by
  have hq:c.q=min p.q (min (1/3) (1/(1+p.A))):=by
    have hu:=congrArg (fun u:Angle=>u.1.1) he
    simpa [angles,reset,stopQ] using hu
  have ha:c.A=p.A:=congrArg Prod.snd he
  have hv:c.q≤1/3:=by rw [hq];exact (min_le_right _ _).trans (min_le_left _ _)
  have hh:c.q≤1/(1+p.A):=by rw [hq];exact (min_le_right _ _).trans (min_le_right _ _)
  have hx:=reaches h.toEdge.rail.choose_spec hv
  have ht: c.k<c.A*c.q:=(div_lt_iff₀ h.left).mp hx
  rw [ha,Params.k] at ht
  linarith only [ht,(le_div_iff₀ (add_pos zero_lt_one w.pos)).mp hh]

end Glade

end Chambers.Ascend.Dune
