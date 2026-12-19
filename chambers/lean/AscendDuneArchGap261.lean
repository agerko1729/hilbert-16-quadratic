import AscendDuneCourseEnds261
import AscendDuneChannelDeck261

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


def Benign (p:Params):=p.q≤1/3 ∨ FourCycles.One.threshold p≤p.p
theorem rest (h:Rest p) (ht:p.θ<0):FourCycles.One.RegularEnd p:=
  ⟨h.range,h.left,h.k_pos,h.pole,ht,h.away⟩
theorem score_eq (h:Sun p):Ascend.score p=p.k*(1+p.A)^2*(FourCycles.One.level p*p.β+p.θ):=by
  have ha:=h.pos
  have hk:=h.k_pos
  unfold Ascend.score FourCycles.One.level Params.p
  field_simp
  unfold Params.k;ring
theorem mismatch (h:Rest p) (ht:p.θ<0) (he:Benign p) (hs:Ascend.score p≤0):Mismatch p:=by
  intro l r hl hu hv hh hg
  have hf:=rest h ht
  have hd:=hf.gap ⟨hl,hu,hv,hh⟩ hg
  have hw:=hd.trans_lt (div_neg_of_neg_of_pos ht h.away)
  have hp:FourCycles.One.threshold p≤p.p:=by
    rcases he with he|he
    · have hi:=FourCycles.One.low_station h.range he ⟨hl,hu,hv,hh⟩ hw
      unfold FourCycles.One.threshold Params.k at *
      linarith only [he,hi]
    exact he
  have ha:=FourCycles.One.Pair.secant_bound ⟨hl,hu,hv,hh⟩ h.range h.k_pos hw hp
  rw [hd,←neg_div,div_lt_iff₀ h.away] at ha
  rw [score_eq h.toSun] at hs
  have he:=add_pos zero_lt_one h.toSun.pos
  exact hs.not_gt (mul_pos (mul_pos h.k_pos (sq_pos_of_pos he)) (by linarith only [ha]))
theorem soft (h:Rest p) (ht:p.θ<0) (he:Benign p) (hs:Ascend.score p≤0):
    ¬Nonempty (Flight p):=fun ⟨u⟩=>Wing.impossible u h.range (mismatch h ht he hs)
theorem nurtured (h:Good (param v)) (hk:Touch 1 false f v) (hv:v.2.2.2=0)
    (ht:(param v).θ<0) (he:Benign (param v)) (hs:Ascend.score (param v)<0)
    (hc:¬circuit (model (param v))):Nurture 1 false v:=by
  have hr:=h.sheet hv
  apply h.parent hv (Channel.safe_weak h hk hv ht.le hc (mismatch hr ht he hs.le))
  simp only [sign,Bool.false_eq_true,↓reduceIte,mul_one]
  exact neg_of_mul_neg_right (hr.first.trans_lt (mul_neg_of_pos_of_neg hr.pos hs)) (pow_nonneg hr.freq_pos.le 3)
end Arch
end Chambers.Ascend.Dune
