import AscendDuneArchStar261
import AscendDuneArchStill261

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
local notation "idx" => FourCycles.One.index
open Shelf (room)
def Peak (p:Params):=1/3<p.q∧largeRadius p<p.A
theorem Peak.higher (h:Peak p) (hp:Sun p):idx p < p.A:=(hierarchy hp h.1).1.trans h.2
theorem Peak.guarded (h:Peak p) (hp:Sun p):Guarded p:=⟨taller hp (h.higher hp).le,.inr h.2⟩
theorem Peak.moved (h:Peak p) (hp:Sun p) (ht:t∈Icc (0:ℝ) 1):largeRadius p<walk p t:=by
  unfold walk
  rcases le_total p.A (port p) with hd|hd
  · exact h.2.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hd) ht.1))
  linarith only [(hierarchy hp h.1).2,mul_le_mul_of_nonpos_left ht.2 (sub_nonpos.mpr hd)]
def traverse (p:Params) (x:ℝ):=locus p (walk p x)
def thrust (p:Params) (x:ℝ):=boost (traverse p x) (jump p (walk p x))
theorem Peak.data (h:Peak p) (hp:Sun p) (hθ:p.θ<0) (ht:t∈Icc (0:ℝ) 1):
    High (traverse p t) ∧ Peak (traverse p t) ∧ Ascend.score (traverse p t)=0 ∧
    0<jump p (walk p t) ∧ ContinuousAt (fun u=>codeP (traverse p u)) t:=by
  have hw:=place hp ht
  have hu:=h.moved hp ht
  have hx:idx p < walk p t:=(hierarchy hp h.1).1.trans hu
  have hs:=locus_score hp hx
  refine ⟨⟨lane hp hw (star_pos hp hθ hx) hθ,(zeros hp hw).1,hs.ge⟩,
    ⟨h.1,hu⟩,hs,jump_pos hp hθ hx hu,?_⟩
  have ha:ContinuousAt (walk p) t:=by unfold walk;fun_prop
  have hv:ContinuousAt (fun x=>star p (walk p x)) t:=(starD hp hx).continuousAt.comp ha
  simp only [traverse,locus,recorded,chart];fun_prop
theorem Peak.sails (h:Peak p) (hp:Sun p) (he:room p p.A≠0) (ht:t∈Ico (0:ℝ) 1):
    Local (traverse p) (velocity p) (thrust p) t:=by
  have hw:=place hp (Ico_subset_Icc_self ht)
  have hh:=runs hp he ht
  have hm:=h.moved hp (Ico_subset_Icc_self ht)
  have hx:idx p < walk p t:=(hierarchy hp h.1).1.trans hm
  have hn:room p (walk p t)≠0:=fun hv=>hh.track.ne (by
    change (line p t).direction.A=0
    rw [Shelf.step,show room (line p t) (line p t).A=0 from hv,zero_div])
  have hD:HasDerivAt (walk p) (velocity p t*(room p (walk p t)/(1+walk p t))) t:=by
    exact hh.track.A.congr_deriv (congrArg (fun y=>velocity p t*y) (Shelf.step (line p t)))
  have hB:HasDerivAt (fun x=>star p (walk p x))
      (velocity p t*(p.k*(p.θ-star p (walk p t))/(walk p t)+jump p (walk p t))) t:=by
    apply ((starD hp hx).comp t hD).congr_deriv
    rw [←impulse hp hx];ring
  exact boosted (v:=fun x=>jump p (walk p x)) hp hw hh.track.pos hn hh.smooth hh.rate hD hB
end Arch
end Chambers.Ascend.Dune
