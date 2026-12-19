import AscendDuneTune261
import AscendDuneInterval261
import AscendDuneSamples261
import AscendDunePhase261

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
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
namespace Sheet
open Restrict (StepsIn)

structure Tip (v : Shelf.Site) : Prop where
  good : Good (param v)
  height : v.2.2.2=0
  tie : (param v).θ=0
  slope : (param v).q*(param v).A=(param v).k

theorem Tip.identity (h : Tip v) {t : ℝ} (hp : Good (param (changeA v t))) :
    omega (param (changeA v t))^3*Hopf.first (model (param (changeA v t))) (vertex (param (changeA v t)))=
      ((param (changeA v t)).A*(param v).q*(param (changeA v t)).β)*t := by
  have he := (hp.sheet h.height).first
  let w:= param (changeA v t)
  have hθ : w.θ=0 := h.tie
  have hw : w.q*w.A-w.k=(param v).q*t := by
    change (param v).q*((param v).A+t)-(param v).k=_
    rw [mul_add,h.slope];ring
  change _ = w.A*score w at he
  rw [he,score,hθ,hw];ring

theorem Tip.first (h : Tip v) : Hopf.first (model (param v)) (vertex (param v))=0 := by
  have hf := h.good.sheet h.height
  have hh := hf.first
  simp only [score,h.tie,h.slope,sub_self,mul_zero,zero_mul,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hf.freq_pos.ne')

theorem Tip.turn (h : Tip v) {t : ℝ} (hp : Good (param (changeA v t))) (ht : side (!b) t) :
    StepsIn (ringAt v.1) (sign b) 1 (zmark (changeA v t)) := by
  apply one hp h.height
  have hh : t*sign b<0 := by cases b <;> simpa [side,sign] using ht
  apply neg_of_mul_neg_right _ (pow_pos (hp.sheet h.height).freq_pos 3).le
  rw [←mul_assoc,h.identity hp,mul_assoc]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hp.pos h.good.left) hp.away) hh

theorem Tip.paired (h : Tip v) (hs : 0<(5-Focused.strength (param v))*sign b) :
    StepsIn (ringAt v.1) (sign b) 2 (zmark v) := by
  have hf := h.good.sheet h.height
  have he := (evalu ..).symm.trans hf.zero
  obtain ⟨hz,ht,P,hP,_⟩ := Hopf.quintic he ((trace ..).symm.trans hf.weak) (h.good.pure _ he) h.first
    (hf.second h.first hs)
  refine ⟨hz,ht,P,hP,?_⟩
  intro hn
  have hh := ((zmark_reg h.good.left).eventually hn).and h.good.near
  obtain ⟨t,ht,hl,hk⟩ := ((sign_freq (!b)).and_eventually (changeA_reg.eventually hh)).exists
  exact hl (h.turn hk ht)

def root (b : Bool) := codeP (Equal.pair b)
theorem tip (b : Bool) : Tip (root b) := by
  let h := Equal.level b
  have he : param (root b)=Equal.pair b := Shelf.recover _
  refine ⟨?_,?_,?_,?_⟩
  · rw [he]
    exact ⟨h.toSun,Equal.pure b,h.away,_,Equal.passive b⟩
  · rw [←Shelf.height_form,he,←height_eq h.range];exact (Equal.rest b).flat
  · rw [he];exact h.tie
  rw [he];cases b <;> norm_num [Equal.pair,Params.k]

theorem fresh {v : Shelf.Site} (hg : Good (param v)) (hv : v.2.2.2=0) (ht : (param v).θ=0)
    (hm : Bautin.Sky.Mismatch (param v)) : Hopf.Clean (model (param v)) (vertex (param v)) := by
  have he := hg.sheet hv
  have hd : Equal.Level (param v) := ⟨hg.toSun,he.pole,ht,hg.away⟩
  exact Equal.clear hg.toSun hg.away hg.pure hm hd.down_miss he.zero he.pos he.weak

theorem paired (b : Bool) : Shared 2 b := by
  have h := tip b
  have hd : 0<(5-Focused.strength (param (root b)))*sign b := by
    rw [root,Shelf.recover];cases b <;>norm_num [Equal.pair,Focused.strength,sign]
  have hm : Bautin.Sky.Mismatch (param (root b)) := by rw [root,Shelf.recover];exact Equal.mismatch b
  obtain ⟨d,hw,he⟩ := eject (n:=1) (h.paired hd) (fresh h.good h.height h.tie hm)
  exact hw.shared (he.trans h.tie)

theorem single (b : Bool) : Shared 1 b := by
  have h := tip (!b)
  obtain ⟨t,ht,hg⟩ := ((sign_freq (!b)).and_eventually (changeA_reg.eventually h.good.near)).exists
  let v:=changeA (root (!b)) t
  have he : (param v).θ=0 := h.tie
  have hh : v.2.2.2=0 := h.height
  have hl : Equal.Level (param v) := ⟨hg.toSun,(hg.sheet hh).pole,he,hg.away⟩
  have hm : Bautin.Sky.Mismatch (param v) := by
    cases b
    · apply Equal.quarter_lo hl rfl
      change 3+t≤3
      exact add_le_of_nonpos_right (show t<0 from ht).le
    apply Equal.half_hi hl rfl
    change 1≤1+t
    exact le_add_of_nonneg_right (show 0<t from ht).le
  obtain ⟨d,hw,he'⟩ := eject (v:=v) (n:=0) (h.turn hg ht) (fresh hg hh he hm)
  exact hw.shared (he'.trans he)

end Sheet
end Chambers.Ascend.Dune
