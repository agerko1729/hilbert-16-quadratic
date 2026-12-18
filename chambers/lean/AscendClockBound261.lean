import AscendFlatCubic261
import AscendClockLower261

/-! At a dual limiting saddle wall, the horizontal
cut already suffices for the mixed-period estimate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
open Ascend (LargerSide fit)
variable {p r : Params} {m y : ℝ}

theorem dual_cut {E : ℝ} (h : Ascend.WideLast p E) (hp : LargerSide p) (hd : h.Dual)
    (u : Flight h.chart.flipped) : res h.chart (slope u.b) 0≤0 := by
  have hc : Continuous (fun v : Ascend.Base => res (fit p v) (slope u.b) 0) := by
    simp only [res,dip,off,g,fit,Params.k];fun_prop
  apply le_of_tendsto (hc.continuousAt.tendsto.comp h.fields)
  apply Eventually.of_forall
  intro n
  have hw := h.mirror n hp
  exact dual_bound hw u rfl rfl ((h.nests n).no_front_fence hw (h.beta n))
    ((h.nests n).no_back_fence hw (h.beta n) (hd n))

theorem at_wall {a : FourCycles.Positive.Profile} (h : LargerSide p) (hb : Ascend.FullBox p a)
    (u : Flight p.flipped) (hs : res p (slope u.b) 0≤0) : ∃ b, ChamberMixed.Wall a b := by
  let m := slope u.b
  let c := 1+2*p.q
  let b := 1+p.q-p.k*c*m
  have hq := h.left
  have hk := sub_pos.mpr h.right
  have hc : 0<c := by unfold c;positivity
  obtain ⟨_,he,hi,_⟩ := u.north.shape hk u.good.endneg
  change p.k*m^2-m=p.C at he
  change 2*p.k*m<1 at hi
  have hl : 1/2<b := by
    have hx := mul_lt_mul_of_pos_right hi hc
    unfold b c at *
    linarith only [hx]
  have hn : b*(1-b)= -p.θ*p.k*c^2 := by
    unfold Params.θ b c
    rw [←he]
    unfold Params.k
    field_simp
    ring
  have hv : 0<1-b := pos_of_mul_pos_right
    (hn.trans_gt (mul_pos (mul_pos (neg_pos.mpr h.theta) hk) (sq_pos_of_pos hc))) (by linarith)
  have hj := congrArg (fun v : Ascend.Base => v.2.2) (Ascend.lift_eq h.hp hb.toRepresents)
  change _-p.θ*a.ρ*a.S=p.j at hj
  have hr : p.k*c^2*res p m 0 = (1-b)*(b*a.ρ*a.S-(1+3*p.q)/(1+p.q)*p.A) := by
    rw [show (1-b)*(b*a.ρ*a.S-(1+3*p.q)/(1+p.q)*p.A)=b*(1-b)*a.ρ*a.S-
      (1-b)*((1+3*p.q)/(1+p.q)*p.A) by ring,hn]
    unfold res
    rw [←hj]
    simp only [off,dip,g,b,c,Params.t,Params.k]
    field_simp
    ring
  have hh := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (show 0≤p.k from hk.le) (sq_nonneg c)) hs
  change p.k*c^2*res p m 0≤0 at hh
  rw [hr] at hh
  refine ⟨b,hl.le,sub_nonneg.mp hv.le,.inl ?_⟩
  rw [hb.q,hb.A]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh hv)

end Chambers.Bautin.Sky

namespace Chambers.Ascend.WideLast
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
variable {p : Params} {E x : ℝ}

theorem calibrated (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual) (u : Flight h.chart.flipped)
    (ht : 0<h.chart.field.trace h.src) (hr : Cross h.chart h.src x)
    (hn : 0≤deriv (FourCycles.Confinement.delta h.chart.field h.src) x) :
    ChamberMixed.Box h.chart := by
  obtain ⟨b,hb⟩ := Bautin.Sky.at_wall h.range h.box u (Bautin.Sky.dual_cut h hp hd u)
  have hA : 0<h.chart.A := h.range.pos
  have hW : FourCycles.Positive.Represents h.chart h.B := h.box.toRepresents
  have hv := mul_neg_of_pos_of_neg (add_pos zero_lt_one hA) (h.alpha ht hr)
  rw [hW.shift_eq] at hv
  have hj := pos_of_mul_neg_right (neg_of_mul_neg_left hv (add_pos hA h.B.S_pos).le)
    (neg_neg_of_pos h.B.u_pos).le
  obtain ⟨G,P,r,hg,_,he,hs⟩ := middle hr hn
  exact ChamberMixed.from_wall h.range.hp hW hj h.range.contrast.le hg he hs hb

end Chambers.Ascend.WideLast