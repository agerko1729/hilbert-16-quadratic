import AscendDuneBias261
import AscendValeSouth261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Equal
open FourCycles (Params)
open Bautin.Sky (Mismatch Flight)
open Bautin (model)
local notation "WW" => FourCycles.Saddle.W
local notation "FF" => FourCycles.Saddle.F
local notation "JJ" => FourCycles.Saddle.J
local notation "SS" => FourCycles.Saddle.S
local notation "PP" => FourCycles.Saddle.pole
variable {c : Params} {l r : ℝ}

structure Level (c : Params) : Prop extends Sun c where
  weak : c.α=0
  tie : c.θ=0
  away : 0<c.β

theorem compare (h : c.saddleRange) (hq : 0<c.q) (ht : c.θ=0)
    (hl : 0<l) (hu : l<c.A) (hv : c.A<r)
    (hh : FourCycles.Saddle.height c l=FourCycles.Saddle.height c r)
    (hw : WW c l=WW c r) :
    FF c l=FF c r ∧ c.β*JJ c l+c.α*PP c l=c.β*JJ c r+c.α*PP c r := by
  have hq' : 1+c.q≠0 := by positivity
  rw [FourCycles.Saddle.height_eq c (by linarith only [hq])] at hh
  have hm : FF c l=FF c r := by linarith only [hh]
  have hf {y} (hy : 0<y) (hn : y≠c.A) := FourCycles.Saddle.force_regular c h.1 h.2.1 hq.ne' hq' h.2.2.2 hy hn
  rw [hf hl hu.ne,hf (h.1.trans hv) hv.ne',hm,ht] at hw
  exact ⟨hm,by linarith only [hw]⟩

theorem Level.down_miss (h : Level c) : Mismatch c.flipped := by
  intro l r hl hu hv ht hw
  obtain ⟨_,he⟩ := compare (c.flipped_range h.range) h.left h.tie hl hu hv ht hw
  obtain ⟨ha,hb⟩ := c.flipped_residues h.pos
  rw [ha,hb,h.weak,neg_zero,zero_div,zero_mul,zero_mul,zero_add,zero_add] at he
  have hp := mul_left_cancel₀ (div_ne_zero (neg_ne_zero.mpr h.away.ne') h.pos.ne') he
  have h₀ := div_neg_of_pos_of_neg (FourCycles.Saddle.S_pos c.flipped hl) (sub_neg.mpr hu)
  have h₁ := div_pos (FourCycles.Saddle.S_pos c.flipped (hl.trans (hu.trans hv))) (sub_pos.mpr hv)
  exact (h₀.trans h₁).ne hp

theorem Level.upper_miss (h : Level c)
    (hm : ∀l r,0<l→l<r→ FF c l=FF c r→ JJ c l≠JJ c r) : Mismatch c := by
  intro l r hl hu hv ht hw
  obtain ⟨hf,he⟩ := compare h.range h.left h.tie hl hu hv ht hw
  simp only [h.weak,zero_mul,add_zero] at he
  exact hm l r hl (hu.trans hv) hf (mul_left_cancel₀ h.away.ne' he)

theorem half (h : Level c) (hq : c.q=1/2) (ha : c.A=1) : Mismatch c := by
  apply h.upper_miss
  intro l r hl hv hf he
  let x:= Real.sqrt l
  let y:= Real.sqrt r
  have hx : 0<x := Real.sqrt_pos.mpr hl
  have hy : 0<y := Real.sqrt_pos.mpr (hl.trans hv)
  have hu : x^2=l := Real.sq_sqrt hl.le
  have ht : y^2=r := Real.sq_sqrt (hl.trans hv).le
  have hn : y-x≠0 := sub_ne_zero.mpr (ne_of_gt (Real.sqrt_lt_sqrt hl.le hv))
  have hk : c.k=1/2 := by rw [Params.k,hq];norm_num
  have hs (a : ℝ) : SS c a=Real.sqrt a := by rw [FourCycles.Saddle.S,hk,Real.sqrt_eq_rpow]
  simp only [FourCycles.Saddle.F,FourCycles.Saddle.J,FourCycles.Saddle.K,hk,hq,ha,hs] at hf he
  change x/(1+l)=y/(1+r) at he
  change x*(-1/(1/2)+(1-1)/(1/2*l)-1/((1+1/2)*l^2))=
    y*(-1/(1/2)+(1-1)/(1/2*r)-1/((1+1/2)*r^2)) at hf
  rw [←hu,←ht] at hf he
  have hp : (y-x)*(x*y-1)=0 := by field_simp at he;linarith only [he]
  have hg := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hn)
  have hz : (y-x)*(3*(x*y)^3-(y^2+x*y+x^2))=0 := by field_simp at hf; linarith only [hf]
  rw [hg] at hz
  have hh := (mul_eq_zero.mp hz).resolve_left hn
  linarith only [hh,hg,sq_pos_of_ne_zero hn]

end Equal
end Chambers.Ascend.Dune
