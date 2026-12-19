import AscendDuneMesaWork261
import AscendDuneMesaHigh261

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


namespace Mesa
open Bautin.Sky (g off railA res)
open Bautin.Sky.Flight (run)
open Arch.Arc
variable {p:Params} (u:Flight p) {a b t s:ℝ}
local notation "N" => Bautin.Sky.slope
local notation "δ₀"=>Bautin.Sky.dip

variable {d n l:ℝ}
theorem work_eq (h:Sun p) (hy:0<y):y*work u l y=y*test p y-(y+l)*drag u y-l*Q u y:=by
  have hq:=h.left
  unfold work weight R D test bonus drag Q run Bautin.Sky.Pull.Rm Params.k off Bautin.Sky.dip g
  field_simp;ring
theorem estimate (h:Sun p) (hy:0<y) (hd:0<d) (hn:0<n) (hl:0<l):
    n*y*work u l y+n*d*test p y+y*(d*test p y+gain u l y)≤pressure u d n l y*((d+y)*(n+y)):=by
  have he:pressure u d n l y*((d+y)*(n+y))-(n*y*work u l y+n*d*test p y+y*(d*test p y+gain u l y))
      = (y+l)*Q u y*(n*d/(d+y)+y^2/(n+y)):=by
    rw [mul_assoc n y,work_eq u h hy]
    unfold pressure rate pulse ratio gain;field_simp;ring
  have hp:0<Q u y:=u.run_pos hy
  rw [←sub_nonneg,he];positivity

theorem envelope (h:Range p):∃d n l r:ℝ,0<d∧1≤n∧0<l∧0<r∧∀y,0<y→ r*(1+y)^2≤pressure u d n l y:=by
  obtain ⟨l,hl,e,he,hW⟩:=positive_work u h
  obtain ⟨M,v,hM,hv,hU⟩:=rise u h l hl
  obtain ⟨B,hB,hC⟩:=finite_bound u l M
  let d:=min 1 (e/(2*B))
  let n:=1+6*B/e
  have hd:0<d:=by unfold d;positivity
  have hd₁:d≤1:=min_le_left ..
  have hd₂:d*B≤e/2:=by
    linarith only [(le_div_iff₀ (show 0<2*B by positivity)).mp (show d≤e/(2*B) from min_le_right ..)]
  have hn₁:1≤n:=le_add_of_nonneg_right (by positivity)
  have hn:=zero_lt_one.trans_le hn₁
  have hn₂:6*B≤n*e:=by unfold n;linarith only [div_mul_cancel₀ (6*B) he.ne',he]
  let f:=fun y:ℝ=>(1+y)^2*((d+y)*(n+y))
  have hf (y:ℝ) (hy:0<y):0<f y:=by unfold f;positivity
  let r:=min (B/f M) (v/f 1)
  have hK:=hf M (zero_lt_one.trans hM)
  have hL:=hf 1 zero_lt_one
  have hr:0<r:=lt_min (div_pos hB hK) (div_pos hv hL)
  refine ⟨d,n,l,r,hd,hn₁,hl,hr,fun y hy=>?_⟩
  have hw:e≤y*work u l y:=by linarith only [(div_le_iff₀ hy).mp (hW y hy)]
  apply (mul_le_mul_iff_left₀ (show 0<(d+y)*(n+y) by positivity)).mp
  rw [mul_assoc r]
  apply le_trans _ (estimate u h.toSun hy hd hn hl)
  change r*f y≤_
  rcases le_total y M with hh|hh
  · have hz:r*f y≤B:=le_trans (mul_le_mul_of_nonneg_left (show f y≤f M by unfold f;gcongr) hr.le)
      ((le_div_iff₀ hK).mp (min_le_left ..))
    obtain ⟨h₁,h₂,h₃⟩:=hC y ⟨hy,hh⟩
    have hs:e/2≤y*work u l y+d*test p y:=by linarith only [hw,hd₂,mul_le_mul_of_nonneg_left h₁ hd.le]
    linarith only [hz,mul_le_mul_of_nonneg_left hs hn.le,h₂,hn₂,
      mul_le_mul_of_nonneg_left h₃ hd.le,mul_le_mul_of_nonneg_right hd₁ hB.le]
  obtain ⟨h₁,h₂⟩:=hU y hh
  have hs:1≤y:=hM.le.trans hh
  have hg (a:ℝ) (ha:0≤a):a+y≤(a+1)*y:=by linarith only [mul_le_mul_of_nonneg_left hs ha]
  have hY:f y≤f 1*y^4:=by
    unfold f
    calc
      _ ≤ ((1+1)*y)^2*(((d+1)*y)*((n+1)*y)) :=by gcongr <;>exact hg _ (by positivity)
      _ = _ :=by ring
  have hR:r*f 1≤v:=(le_div_iff₀ hL).mp (min_le_right ..)
  linarith only [mul_le_mul_of_nonneg_right hR (show 0≤y^4 by positivity),mul_le_mul_of_nonneg_left hY hr.le,
    mul_le_mul_of_nonneg_left h₂ hy.le,mul_pos hn (he.trans_le hw),mul_pos (mul_pos hn hd) h₁,mul_pos (mul_pos hy hd) h₁]

end Mesa

end Chambers.Ascend.Dune
