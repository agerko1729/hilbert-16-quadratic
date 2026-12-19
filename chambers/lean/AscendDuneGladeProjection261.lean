import AscendDuneGladeBase261
import AscendFullReach261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
end Glade
end Chambers.Ascend.Dune
namespace Chambers.Ascend.GladeProjection
open FourCycles Saddle One
variable {p:Params} {b:Positive.Profile} (h:Duets.Cold p b) {y r:ℝ} {G:Orbit} {P:ℝ→ℝ} {m:Plane}
include h
theorem short (hw:p.A≤b.ρ) (hy : -1≤y) (hr : y<p.A) (he : y≠0) (hn : 0≤N p y) : 0<p.R y := by
  rw [decomposition h.toLargerSide.hp he,h.repr.correction_eq]
  have hq := h.left
  have hk := sub_pos.mpr h.right
  have ha := sub_pos.mpr hr
  have hh : 0≤1+y := by linarith
  exact sub_pos.mpr (lt_of_lt_of_le
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (sub_neg.mpr (hr.trans_le hw)))
      (by linarith [h.high])) (by positivity))

theorem raised (hy : 0<y) (hn : N p y<0) : 0<F p y := by
  have hq := h.left
  have hk := sub_pos.mpr h.right
  apply mul_pos (S_pos p hy)
  have e : K p y= -N p y / ((1-p.q)*p.q*(1+p.q)*y^2) := by
    unfold K N Params.k
    field_simp
    ring
  rw [e]
  exact div_pos (neg_pos.mpr hn) (by positivity)

theorem reaches (hh:p.A≤ index p) (hg : G⊆upperHalfPlane) (hr : ReturnAt p.field G P r) (hd : 1≤deriv P r)
    (hy : y∈Ioo 0 p.A) (hn : N p y<0) : ∃ z∈G, z.2 ≤ y := by
  obtain ⟨L,rfl,d,he⟩ := flights_of_return h.toLargerSide.hp hg hr
  refine ⟨L.z d.a,mem_range_self _,?_⟩
  change d.lo ≤ y
  by_contra! hv
  rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonneg] at hd
  let z := d.paired h.toLargerSide.hp
  let v := Positive.Flights.of_saddle z
  let w := v.wings h.repr
  have hr : b.k/b.q = index p := by simp [Positive.Profile.k,h.repr.q,index,Params.k]
  have hq := h.left
  have hk : 0<p.k := sub_pos.mpr h.right
  have ha : b.A≤b.k/b.q := by
    rw [h.repr.A,hr];exact hh
  have he' := height_anti p h.toLargerSide.hp ⟨hy.1,hy.2.le⟩ ⟨d.pos d.a,d.middle.1.le⟩ hv
  have ht : ∀ x∈Ioc 0 (min v.i.h v.e.h), w.r x≤b.k/b.q := by
    intro x hx
    rw [hr]
    change z.n x ≤ index p
    by_contra! hx'
    have hneg := F_after h.toLargerSide.hp hq hk hx'
    have hpos := raised h hy.1 hn
    have he := (z.right x ⟨hx.1,hx.2.trans (min_le_right _ _)⟩).2
    have hh : x ≤ Saddle.height p d.lo := hx.2.trans (min_le_left _ _)
    have hh' : Saddle.height p (z.n x) < Saddle.height p y := he.trans_lt (hh.trans_lt he')
    rw [Saddle.height_eq p (by linarith)] at hh'
    linarith only [hh',hneg,hpos]
  exact hd.not_gt (w.narrow_duration ht v.common ha)

theorem projection (hw:p.A≤b.ρ) (hi:p.A≤ index p) (hg : G⊆upperHalfPlane) (hr : ReturnAt p.field G P r) (hd : 1≤deriv P r)
    (hm : p.field.eval m=0) (hx : p.A≤m.2) (hs : Surrounds G m) (hy : y∈Ioo 0 p.A) : 0<p.R y := by
  rcases lt_or_ge (N p y) 0 with hl|hl
  swap
  · exact short h hw (by linarith [hy.1]) hy.2 hy.1.ne' hl
  obtain ⟨L,rfl,d,_⟩ := flights_of_return h.toLargerSide.hp hg hr
  obtain ⟨_,⟨t,rfl⟩,hv⟩ := reaches h hi hg hr hd hy hl
  obtain ⟨u⟩ := hor.nonempty_span L (hor_T p)
  have ht := u.lo t
  simp only [Perko.Chart.height] at ht
  exact (restoring_signs L h.toLargerSide.hp.2.2.2 d.pos u m hs hm).1 y ⟨ht.trans hv,hy.2.trans_le hx⟩


end Chambers.Ascend.GladeProjection
namespace Chambers.Ascend.Dune
open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Dune.Stream (lo D₁ E₁)
local notation "Φ"=>Stream.P
open Stream.Rill (total)
variable {P:Positive.Profile}

theorem BasePoint.enclosed (h:BasePoint p m) (ha:p.α=0) (hb:Fence.Two.Below p)
    (hx:Cross p m x) (hd:0≤deriv (Δ p m) x):Good p:=by
  rcases le_or_gt 0 (lo p) with ht|ht
  · exact h.weak_good ha hb ht
  have hi:p.A≤ idx p:=by
    apply (le_div_iff₀ h.left).mpr
    unfold lo at ht;linarith only [h.pos,ht]
  obtain ⟨b,u⟩:=h.shape
  let k:=(h.joined ha).2
  have hu:p.A≤b.ρ:=by
    have he:=(Fence.Two.levels u.repr).1
    rw [k.flat,eq_comm,mul_eq_zero] at he
    have hf: b.d = 0 := (mul_eq_zero.mp (he.resolve_right (add_pos h.pos b.S_pos).ne')).resolve_left b.u_pos.ne'
    unfold Positive.Profile.d at hf
    rw [u.repr.A] at hf
    exact (sub_eq_zero.mp hf).ge
  obtain ⟨G,Q,r,hG,hS,hQ,hD⟩:=Ascend.middle hx hd
  exact k.unbroken h.angle.le (fun _ hy hh=>GladeProjection.projection u hu hi hG hQ hD hx.zero (h.weak ha).ge hS ⟨hy,hh⟩)
    (fun _ hy hr=> hb _ ⟨hy,hr⟩)

end Glade

end Chambers.Ascend.Dune
