import AscendDuneCliffs261
import AscendDuneSurge261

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
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Fence.Two in
theorem Sun.forward (h : Sun c) : ∃m, c.field.eval m=0 ∧ 0<m.2 := by
  have ha : 0<project c 0 := by
    have := h.left;have := h.pos;have : 0<c.t := by unfold Params.t;positivity
    simp [project];positivity
  have hC := h.down
  have hb : project c 1<0 := by simpa [project] using hC
  have hc : Continuous (project c) := by unfold project;fun_prop
  obtain ⟨v,hv,hh⟩ := intermediate_value_Ioo' (show (0:ℝ)≤1 by norm_num) hc.continuousOn ⟨hb,ha⟩
  have hn := sub_pos.mpr hv.2
  let r := v/(1-v)
  have hr := div_pos hv.1 hn
  have he : quartic c r*(1-v)^4=project c v := by
    unfold quartic project r
    field_simp
  rw [value hr.ne',hh] at he
  have hg := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hn.ne'))).resolve_left (pow_ne_zero _ hr.ne')
  exact ⟨(c.xNull r,r),by rw [c.field_nullcline hr.ne',hg];rfl,hr⟩


theorem Sun.rear (h : Sun c) : ∃z:Plane,z.2<0 ∧ c.field.eval z=0 := by
  obtain ⟨m,hz,hy⟩ := h.flip.forward
  let u := c.flipped.flipConjugacy h.flip.pos.ne'
  have ht := u.equilibrium hz
  change c.flipped.flipped.field.eval (c.flipped.flipPoint m)=0 at ht
  rw [c.flipped_flipped h.pos.ne'] at ht
  exact ⟨_,div_neg_of_neg_of_pos (neg_neg_of_pos hy) h.flip.pos,ht⟩

theorem Rest.unbroken (h:Rest c) (ht:c.θ≤0)
    (hp:∀y,0<y→y<c.A→0<c.R y) (hm:∀y,-1≤y→y<0→0<c.R y) : Good c := by
  refine ⟨h.toSun,?_,h.away,h.toSun.rear⟩
  intro m he
  rw [←determinant]
  obtain ⟨hn,hx,h₀,hz,_⟩ := station h.toSun ((evalu ..).trans he)
  rcases hn.lt_or_gt with hy|hy
  · have hv:m.2< -1 := lt_of_not_ge fun hh=>(hm _ hh hy).ne' h₀
    rw [hz]
    exact mul_pos (neg_pos.mpr hy) (Rock.inflow h ht hv h₀)
  rcases lt_trichotomy m.2 c.A with hh|hh|hh
  · exact ((hp _ hy hh).ne' h₀).elim
  · rw [hh,h.anchor] at hx
    have hf:m=vertex c := Prod.ext hx hh
    rw [hf];exact h.positive
  rw [hz]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hy) (Rock.outfall h ht hh h₀)

namespace Surge
theorem good (h:Good c) (he:c.α=0) {t:ℝ} (ht:0≤t) (hv:t≤-c.θ) : Good (go c t) := by
  have hs:=h.rest he
  have hr:=rest hs ht hv
  have hh(y:ℝ):c.R y≤(go c t).R y := by rw [force];exact le_add_of_nonneg_right (by positivity)
  apply hr.unbroken (by rw [heading];linarith only [hv])
  · intro y hy ho
    apply lt_of_lt_of_le _ (hh y)
    exact lt_of_not_ge fun hn=>hs.flat.ge.not_gt (fall h.pure hy ho hn)
  intro y ho hy
  have hd:0<c.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.away
  apply lt_of_lt_of_le _ (hh y)
  rcases ho.eq_or_lt with rfl|ho
  · exact hd
  exact rise h.pure hy ho hd.le
end Surge
end Chambers.Ascend.Dune
