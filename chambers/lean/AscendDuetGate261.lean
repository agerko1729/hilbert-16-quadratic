import AscendDuetArrival261

/-! A pure affine zero set gives unique zeros of both signs. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv)
open Bautin (model)
open Bautin.Sky (Pure)
variable {p : Params} {m : Plane} {b : FourCycles.Positive.Profile}

theorem convex_zero (h : Pure (model p)) {y : ℝ} (hy : 0<y) (hr : p.R y=0) :
    slope p y<0 := by
  have hf : p.field.eval (p.xNull y,y)=0 := by rw [p.field_nullcline hy.ne',hr];rfl
  have hh := h _ ((evalu _ _).symm.trans hf)
  rw [←determinant,FourCycles.Confinement.det_eq _ hy.ne'] at hh
  exact neg_of_mul_pos_right hh (neg_nonpos.mpr hy.le)

theorem pure_well (w : LargerSide p) (h : Pure (model p)) (he : p.field.eval m=0) (hy : 0<m.2) :
    Well p m := by
  refine ⟨w,hy,he,(determinant _ _).trans_gt (h m ((evalu _ _).symm.trans he)),?_⟩
  have key (u z : ℝ) (hu : 0<u) (he : p.R u=0) (hf : p.R z=0) : ¬u<z := by
    intro hlt
    have hd (y : ℝ) (hy : y∈Icc u z) := (slope_deriv p (hu.trans_le hy.1).ne').neg
    have hh := FourCycles.Excursion.upcross (f:= -p.R) hlt (fun y hy => (hd y hy).differentiableAt)
      (fun y hy he' => by
        rw [(hd y hy).deriv]
        exact neg_pos.mpr (convex_zero h (hu.trans_le hy.1) (neg_eq_zero.mp he'))) (by simp [he])
    simp [hf] at hh
  intro a ha hv
  obtain ⟨_,h₁,h₂,_⟩ := axis_zero w he
  obtain ⟨_,h₃,h₄,_⟩ := axis_zero w hv
  have hr := le_antisymm (le_of_not_gt (key _ _ hy h₂ h₄)) (le_of_not_gt (key _ _ ha h₄ h₂))
  exact Prod.ext (by rw [h₃,hr,h₁]) hr

theorem pure_below (w : LargerSide p) (h : Pure (model p)) (hh : 0<p.R (-1)) :
    Fence.Two.Below p := by
  obtain ⟨m,hm,hy⟩ := find_zero w.mirror
  let z := pure_well w.mirror (w.pure_back h) hm hy
  have ha := w.pos
  have hv : 0<p.flipped.R (1/p.A) := by
    rw [p.flipped_R ha.ne',show -p.A*(1/p.A)= -1 by field_simp]
    exact div_pos hh (sq_pos_of_pos ha)
  have he := (z.sign_R (one_div_pos.mpr ha)).1.mp hv
  intro y hy
  have hl : -y/p.A≤1/p.A := div_le_div_of_nonneg_right (by linarith only [hy.1]) ha.le
  have ht := (z.sign_R (div_pos (neg_pos.mpr hy.2) ha)).1.mpr (hl.trans_lt he)
  rw [p.flipped_R ha.ne',show -p.A*(-y/p.A)=y by field_simp] at ht
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos ha)).mp ht

theorem below_trace (h : Well p m) (hh : p.R p.A≤0) : p.field.trace m≤0 := by
  have he : m.2≤p.A := le_of_not_gt (fun e => ((h.sign_R h.region.pos).1.mpr e).not_ge hh)
  rw [Params.mark_trace h.region.hp h.upper h.zero,Params.h]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
    (by linarith [h.upper])) h.upper.le

theorem cold (w : LargerSide p) (hh : p.R p.A≤0) (hg : 0<p.β)
    (hk : FourCycles.Positive.correction p 0<0) : ∃b,Cold p b := by
  obtain ⟨u,hu⟩ := FourCycles.One.represented w.pos w.left (left_k w) w.theta hk
  have hs : u.d≤0 := by
    rw [(Fence.Two.levels hu).1] at hh
    exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_left hh (add_pos w.pos u.S_pos)) u.u_pos
  have hb : 0<p.R (-1) := (div_pos_iff_of_pos_right (add_pos zero_lt_one w.pos)).mp hg
  rw [(Fence.Two.levels hu).2] at hb
  exact ⟨u,w,hu,hs,sub_pos.mp (pos_of_mul_pos_right hb (mul_pos u.u_pos (add_pos u.ρ_pos zero_lt_one)).le)⟩

theorem Cold.banks (w : Cold p b) (h : Well p m) (ht : p.field.trace m≤0)
    (hp : Pure (model p)) (hc : Carry p) : Banks p b m := by
  obtain ⟨a,ha,hy⟩ := hc
  exact ⟨h,w,pure_below h.region hp w.secondary,band h.region w.repr (w.ceiling h ht ha hy).le,ht⟩

theorem Cold.beta (h : Cold p b) : 0<p.β := div_pos h.secondary (add_pos zero_lt_one h.pos)
theorem Cold.corner (h : Cold p b) : FourCycles.Positive.correction p 0<0 := by
  rw [h.repr.correction_eq,zero_sub,zero_add]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (neg_neg_of_pos b.ρ_pos)) b.S_pos

theorem Banks.focus (h : Banks p b m) (hv : p.R p.A=0) : m=vertex p ∧ Focused p := by
  have ha := h.toWell.unique_R h.region.pos hv
  have ht : p.field.trace m=0 := by
    rw [Params.mark_trace h.region.hp h.upper h.zero,Params.h,←ha,sub_self,zero_mul,zero_div]
  obtain ⟨hm,he⟩ := wide_vertex h.region h.zero h.upper ht
  exact ⟨hm,⟨h.region.hp,h.region.left,left_k h.region,he,h.region.theta,h.cold.beta⟩,hm ▸ h.positive⟩

end Chambers.Ascend.Duets
