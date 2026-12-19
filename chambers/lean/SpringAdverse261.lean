import SpringWalls261
import SpringPole261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
variable (h:Dock f p M N m) (hr:Ray p r)
include h hr
theorem rate:spin p m*fee p r<0:=by
  rw [turns h]
  obtain ⟨l,u,hl,hm,hu,he,hf⟩:=walls h hr
  have hs (x:ℝ) (hx:x∈Icc l u):0≤stripe p r x:=lining hr he.ge hf.ge hx
  have hc:ContinuousOn (well p) (Icc l u):=fun x hx=>(slope (hl.trans_le hx.1).ne').continuousAt.continuousWithinAt
  have ha:=sq_pos_of_pos hr.2.2
  rcases h.family.wind.lt_or_gt with hv|hv
  · apply mul_neg_of_neg_of_pos hv
    by_contra! hn
    have hj:well p l≤0:=nonpos_of_mul_nonpos_right ((edge hr hl he).trans_le hn) ha
    have hex:∃a,l≤a ∧ a<M ∧ well p a≤0 ∧ (N<M → N≤a):=by
      by_cases hN:N∈Ioo l M
      · exact ⟨N,hN.1.le,hN.2,(rightPole h.family hN.2 (hl.trans hN.1)).le,fun _=>le_rfl⟩
      exact ⟨l,le_rfl,hm,hj,fun hb=>le_of_not_gt fun hh=>hN ⟨hh,hb⟩⟩
    obtain ⟨a,h₁,h₂,h₃,h₄⟩:=hex
    obtain ⟨b,hb,hk⟩:=(((mark_slope h).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT h₂)).exists
    obtain ⟨y,hy,hz⟩:=intermediate_value_Icc hk.1.le (hc.mono (Icc_subset_Icc h₁ (hk.2.trans hu).le)) ⟨h₃,(hb.1 hk.2).le⟩
    have h₅:y<M:=hy.2.trans_lt hk.2
    have h₆:0<y:=hl.trans_le (h₁.trans hy.1)
    have h₇:N<M → N<y:=fun hh=>((h₄ hh).trans hy.1).lt_of_ne fun he=>h.family.pole (he.symm ▸ h₆) (he.symm ▸ hz)
    exact noHit h hr h₆ hz (hs _ ⟨h₁.trans hy.1,(h₅.trans hu).le⟩)
      (inside_dn h.family h₅ h₆ h₇) (mul_pos_of_neg_of_neg (sub_neg.mpr h₅) hv)
  apply mul_neg_of_pos_of_neg hv
  by_contra! hn
  have hj:0≤well p u:=nonneg_of_mul_nonneg_right ((edge hr (hl.trans (hm.trans hu)) hf).symm ▸ hn) ha
  have hex:∃a,a≤u ∧ M<a ∧ 0≤well p a ∧ (M<N → a≤N):=by
    by_cases hN:N∈Ioo M u
    · exact ⟨N,hN.2.le,hN.1,(leftPole h.family hN.1).le,fun _=>le_rfl⟩
    exact ⟨u,le_rfl,hu,hj,fun hb=>le_of_not_gt fun hh=>hN ⟨hb,hh⟩⟩
  obtain ⟨a,h₁,h₂,h₃,h₄⟩:=hex
  obtain ⟨b,hb,hk⟩:=(((mark_slope h).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT h₂)).exists
  obtain ⟨y,hy,hz⟩:=intermediate_value_Icc hk.2.le (hc.mono (Icc_subset_Icc (hm.trans hk.1).le h₁)) ⟨(hb.2 hk.1).le,h₃⟩
  have h₅:M<y:=hk.1.trans_le hy.1
  have h₆:0<y:=hl.trans (hm.trans h₅)
  have h₇:M<N → y<N:=fun hh=>(hy.2.trans (h₄ hh)).lt_of_ne fun he=>h.family.pole (he ▸ h₆) (he ▸ hz)
  exact noHit h hr h₆ hz (hs _ ⟨(hm.trans h₅).le,hy.2.trans h₁⟩)
    (inside_up h.family h₅ h₇) (mul_pos (sub_pos.mpr h₅) hv)
end Slope
end Chambers.Rock.Spring