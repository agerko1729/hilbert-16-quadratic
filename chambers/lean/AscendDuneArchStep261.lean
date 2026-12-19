import AscendDuneArchBoost261
import AscendDuneArchGrade261
import AscendDuneArchMarch261
import AscendDuneArchLowFall261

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
def velocity (p:Params) (x:ℝ):=(1+walk p x)/(p.k*(1-x))
def line (p:Params):=sweep p (walk p) (breadth p)
theorem line_zero (h:Rest p) (he:room p p.A≠0):line p 0=p:=by simp [line,sweep,breadth,initial he,self h]
theorem score_line (h:Sun p) (ht:t∈Icc (0:ℝ) 1):Ascend.score (line p t)=value p t:=by
  unfold Ascend.score
  rw [show (line p t).β=breadth p t from (zeros h (place h ht)).2]
  rfl
theorem runs (h:Sun p) (he:room p p.A≠0) (ht:t∈Ico (0:ℝ) 1):
    Local (line p) (velocity p) (fun x=>breeze (line p x)) t:=by
  have hw:=place h (Ico_subset_Icc_self ht)
  have hk:=h.k_pos
  have hp:=sub_pos.mpr ht.2
  have hd:port p-p.A≠0:=(mul_ne_zero_iff.mp ((room_id h _).symm.trans_ne he)).2
  have hn:room p (walk p t)≠0:=by rw [depth h];positivity
  have hu:0<velocity p t:=by unfold velocity;positivity
  have hA:ContDiffAt ℝ 1 (walk p) t:=by unfold walk;fun_prop
  have hS:ContDiffAt ℝ 1 (velocity p) t:=by unfold velocity;fun_prop (disch:=positivity)
  have hD:HasDerivAt (walk p) (velocity p t*(room p (walk p t)/(1+walk p t))) t:=by
    apply (((hasDerivAt_id' t).const_mul (port p-p.A)).const_add p.A).congr_deriv
    unfold velocity
    rw [depth h];field_simp
  have hB:HasDerivAt (breadth p) (velocity p t*(p.k*(p.θ-breadth p t)/(walk p t)+0)) t:=by
    apply ((rateD h hw hn).comp t hD).congr_deriv
    unfold breadth;field_simp;ring
  simpa only [boost_zero,line] using boosted (v:=fun _=>0) h hw hu hn hA hS hD hB
theorem tall (h:Sun p) (ht:p.θ<0) (hb:0<p.β) (hs:0≤Ascend.score p):FourCycles.One.index p<p.A:=by
  have ha:=h.pos
  have hk:=h.k_pos
  apply (div_lt_iff₀ h.left).mpr
  by_contra! he
  unfold Ascend.score at hs
  exact hs.not_gt (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
    (mul_neg_of_pos_of_neg (by positivity) ht))
theorem taller (h:Sun p) (he:FourCycles.One.index p≤p.A):0<lo p:=by
  unfold lo
  linarith only [h.pos,(div_le_iff₀ h.left).mp he]
theorem small_room (h:Sun p) (hq:p.q≤1/3) (ha:FourCycles.One.index p<p.A):room p p.A<0:=by
  have hm:=index_high h hq
  have hv:2*p.k<p.k*p.A:=by linarith only [mul_lt_mul_of_pos_left (hm.trans_lt ha) h.k_pos]
  unfold room Params.k at *
  linarith only [hq,hv]
theorem high_quiet (h:Sun p) (ht:p.θ<0) (hb:0<p.β) (hq:p.q≤1/3) (hs:0≤Ascend.score p):Quiet p:=by
  have ha:2<p.A:=(index_high h hq).trans_lt (tall h ht hb hs)
  exact (mul_le_mul_of_nonneg_right (show 3≤2*p.A by linarith) (neg_pos.mpr ht).le).trans
    (large_quiet h hq ht hb hs).le
end Arch
end Chambers.Ascend.Dune
