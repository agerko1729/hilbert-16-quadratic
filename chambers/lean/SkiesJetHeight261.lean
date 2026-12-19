import SkiesJetCaps261
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
def C₁ (M:ℝ):=M^3*(2+M)+M+2*M^2
def C₂ (p M:ℝ):=M^4*C₀ p M*C₁ M
namespace Sides
variable {P:Table} {M:ℝ} (s:Sides P M)
include s
theorem q_cap (ho:P.Opened) (hl:P.L≤0) (ht:2≤P.h): -P.Qend≤C₁ M*P.h:=by
  obtain ⟨he,hf,hg,hh⟩:=P.series
  have hj:=P.inside ho
  have hk:0<P.g1:=he.trans hf
  have hm:P.g2≤M:=hh.le.trans s.bound
  have hn:P.g1≤M:=hg.le.trans hm
  have hu:1-P.e≤P.U0:=by rw [P.one_sub_e];exact div_le_self (P.small ho).le P.kbig.le
  have h₁: -P.term≤P.v*P.U0+1:=by
    unfold term;linarith only [mul_le_mul_of_nonneg_left hu P.side.le,mul_pos he hk,hj]
  have h₂:P.e*P.tail≤P.v*M+M^2:=by
    have ha:P.tail≤P.v*M+M^2:=by
      unfold tail
      linarith only [mul_le_mul_of_nonneg_left hn P.side.le,mul_le_mul hn hm (hk.trans hg).le s.hp.le,P.side,hk]
    have hp:0≤P.v*M+M^2:=add_nonneg (mul_pos P.side s.hp).le (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left ha he.le,mul_le_mul_of_nonneg_right hj.le hp]
  have h₃:=mul_le_mul_of_nonneg_right (mul_le_mul s.outside s.vv P.side.le (mul_pos s.hp P.hp).le) (P.small ho).le
  have h₄:=mul_le_mul_of_nonneg_left (s.hsmall hl ht).2 (mul_nonneg (sq_nonneg M) P.hp.le)
  unfold C₁ Qend
  linarith only [mul_le_mul_of_nonneg_left h₁ P.Ap.le,h₂,h₃,h₄,s.outside,
    mul_le_mul_of_nonneg_right s.vv s.hp.le,mul_le_mul_of_nonneg_left P.hbig.le (sq_nonneg M)]
theorem room_cap (ha:P.h<P.A) (ho:P.Opened) (hl:P.L≤0) (ht:2≤P.h):
    P.h*(-P.lam'^2*Patch.high P.p P.point)≤C₂ P.p M:=by
  have hs:=s.hp
  have hc:0<C₁ M:=by unfold C₁;positivity
  have hz:0≤C₀ P.p M:=(mul_pos (Real.rpow_pos_of_pos P.big _) P.Dpos).le.trans s.weight
  have h₁:=pow_le_pow_left₀ (mul_pos P.hp P.lampos).le (s.lamsmall ha (s.hsmall hl ht).1) 2
  have h₂:=mul_le_mul s.weight (s.q_cap ho hl ht) (neg_pos.mpr (P.Qneg ho)).le hz
  rw [P.moment]
  unfold C₂
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg P.hp.le (sq_nonneg P.lam')),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg hz hc.le)]
end Sides
end Chambers.Skies.Median.Jet.Table
namespace Chambers.Skies.Median.Jet.Patch
open Jet.Table (Sides bound C₂ shell)
variable {p M d D:ℝ} {x:Patch}
def height (p d D:ℝ):=max 2 (max (16*(Table.bound p d D)^3) (C₂ p (Table.bound p d D))/d)
structure Range (p d D:ℝ) (x:Patch):Prop extends Terrain p x where
  cube:d≤box p x
  cube':box p x≤D
  depth:d≤Patch.depth p x
  cap:d≤size p x ∨ d≤room p x
theorem Range.sides (h:Range p d D x) (hd:0<d):Sides h.toTerrain.toBase.table (bound p d D):=by
  let P:=h.toTerrain.toBase.table
  have hf:0<(Patch.h p x)^2:=sq_pos_of_pos P.hp
  exact shell h.toTerrain.toBase.wobbles h.opens hd ((le_div_iff₀ hf).mp h.cube) ((div_le_iff₀ hf).mp h.cube')
theorem Range.hcap (h:Range p d D x) (hd:0<d):Patch.h p x≤height p d D:=by
  let P:=h.toTerrain.toBase.table
  rcases le_total P.h 2 with ha|ha
  · exact ha.trans (le_max_left ..)
  have hs:=h.sides hd
  apply le_trans _ (le_max_right ..)
  apply (le_div_iff₀ hd).mpr
  rcases h.cap with hv|hv
  · exact ((mul_le_mul_of_nonneg_left hv P.hp.le).trans (hs.size_cap h.opens h.merit.le ha)).trans (le_max_left ..)
  exact ((mul_le_mul_of_nonneg_left hv P.hp.le).trans
    (hs.room_cap h.toTerrain.toBase.wobbles.2 h.opens h.merit.le ha)).trans (le_max_right ..)
end Chambers.Skies.Median.Jet.Patch