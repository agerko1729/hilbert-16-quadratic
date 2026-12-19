import AscendDuneBraidWarm261
import AscendDuneRillHigh261
import AscendDuneTwigTie261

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


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

structure Head (p:Params):Prop extends Sun p where
  zero:p.α=0
  away:0<p.β
  score:Ascend.score p=0
  angle:0≤p.θ
  high:p.q<1/3
  large:5<Focused.strength p
theorem head (w:Braid.Warm p):Head p:=
  ⟨w.toSun,w.mark.pole,w.away,w.score,w.mark.theta.le,w.mark.high,w.large⟩
def ledge (p:Params) (s:ℝ):=p.k*s-(1+p.q)

namespace Head
variable (h:Head p)
include h
theorem tall:2<p.A:=by
  have hb:=h.large;unfold Focused.strength at hb
  linarith only [hb,mul_lt_mul_of_pos_right h.high (add_pos zero_lt_one h.pos)]
theorem step:0<ledge p p.A:=by
  unfold ledge
  have ht:=mul_lt_mul_of_pos_left h.tall h.toSun.k_pos
  unfold Params.k at ht ⊢
  linarith only [ht,h.high]
theorem eqn:p.β*(p.k-p.q*p.A)=p.k*(1+p.A)^2*p.θ:=by
  have hs:=h.score
  unfold Ascend.score at hs
  linarith only [hs]
theorem length:p.A≤ idx p:=by
  apply (le_div_iff₀ h.left).mpr
  have hg:=nonneg_of_mul_nonneg_right (h.eqn.trans_ge (mul_nonneg
    (mul_nonneg h.toSun.k_pos.le (sq_nonneg _)) h.angle)) h.away
  linarith only [hg]
theorem upper (hy:0<y):Stream.P p y<p.β:=by
  have ht:=sub_neg.mpr (lt_trans (show (1:ℝ)<2 by norm_num) h.tall)
  have hh:0<1+p.q:=add_pos zero_lt_one h.left
  have he:(1+p.q)*(1-p.A)*y-p.q*p.A<0:=by
    linarith only [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh ht) hy,mul_pos h.left h.pos]
  have hn:Rock.L p y<0:=add_neg_of_neg_of_nonpos h.down (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he.le) (sq_nonneg _))
  exact (mul_neg_of_pos_of_neg (add_pos zero_lt_one hy) hn).trans h.away
theorem area (ht:0<p.θ):Basin.Area p:=by
  have ha:=h.pos
  have hk:=h.toSun.k_pos
  have hi:0<p.k*(1+p.A)^2:=by positivity
  have hc:p.f p.p*(p.k*(1+p.A)^2)=p.k-p.q*p.A:=by
    unfold Params.f Params.p;field_simp;unfold Params.k;ring
  have hcut:p.β*p.f p.p=p.θ:=by
    apply mul_right_cancel₀ hi.ne';rw [mul_assoc,hc,h.eqn,mul_comm]
  have hv:(1+p.A)^2*p.θ<p.β:=by
    apply lt_of_mul_lt_mul_left (a:=p.k) _ hk.le
    linarith only [h.eqn,mul_pos h.away (mul_pos h.left ha)]
  have hr:2*(1+p.A)*p.θ<p.β:=by
    linarith only [hv,mul_pos (mul_pos (add_pos zero_lt_one ha)
      (show 0<p.A-1 by linarith only [h.tall])) ht]
  have hh:0<p.β-p.θ:=by linarith only [hr,ht,mul_pos ha ht]
  exact ⟨⟨by linarith only [h.left],h.high,h.left.ne',h.down.ne,ht⟩,
    h.large.le,h.zero.ge,hr.le,hcut.le,fun hn=>(hn.not_ge h.left.le).elim,
    fun _=>h.zero.trans_le (mul_pos ha hh).le⟩
theorem good (hr:∀y∈Ico (-1:ℝ) 0,Stream.P p y<p.β):Good p:=by
  rcases h.angle.eq_or_lt with ht|ht
  · apply Equal.Level.good (⟨h.toSun,h.zero,ht.symm,h.away⟩ : Equal.Level p)
    intro y hy hn
    exact sub_neg.mpr (hn.lt_or_gt.elim (fun hh=>hr _ ⟨hy.1,hh⟩) h.upper)
  apply Braid.good h.toSun (h.area ht)
  intro y hy hl
  rw [Stream.force h.toSun hl.ne,h.zero,zero_mul,sub_zero]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (hl.trans h.pos)) (sub_neg.mpr (hr _ ⟨hy,hl⟩))
end Head
end Plateau

end Chambers.Ascend.Dune
