import AscendFullBox261
import AscendRoots261
import AscendNarrow261

/-! Every upper nonattracting orbit reaches past the entire potentially
dangerous part of the left wing. This also prevents collapse into a
weak focus if the potential obstruction is present in the limit. -/
open Set
noncomputable section
namespace Chambers.Ascend.FullBox
open FourCycles Saddle One
variable {p : Params} {b : Positive.Profile} (h : FullBox p b) {y r : ℝ}
  {G : Orbit} {P : ℝ → ℝ} {m : Plane}
include h

theorem raised (hy : 0<y) (hn : N p y<0) : 0<F p y := by
  have hq := h.basic.2.1
  have hk := sub_pos.mpr h.basic.2.2
  apply mul_pos (S_pos p hy)
  have e : K p y= -N p y / ((1-p.q)*p.q*(1+p.q)*y^2) := by
    unfold K N Params.k
    field_simp
    ring
  rw [e]
  exact div_pos (neg_pos.mpr hn) (by positivity)

theorem reaches (hg : G⊆upperHalfPlane) (hr : ReturnAt p.field G P r) (hd : 1≤deriv P r)
    (hy : y∈Ioo 0 p.A) (hn : N p y<0) : ∃ z∈G, z.2 ≤ y := by
  obtain ⟨L,rfl,d,he⟩ := flights_of_return h.hp hg hr
  refine ⟨L.z d.a,mem_range_self _,?_⟩
  change d.lo ≤ y
  by_contra! hv
  rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonneg] at hd
  let z := d.paired h.hp
  let v := Positive.Flights.of_saddle z
  let w := v.wings h.toRepresents
  have hr : b.k/b.q = index p := by simp [Positive.Profile.k,h.q,index,Params.k]
  have hq := h.basic.2.1
  have hk : 0<p.k := sub_pos.mpr h.basic.2.2
  have ha : b.A≤b.k/b.q := by
    rw [h.A,hr]
    by_contra! h'
    have hu := (div_lt_iff₀ hq).mp h'
    change 1-p.q < _ at hu
    exact hn.not_ge (h.positive_N (by linarith only [hu,h.basic.1])).le
  have he' := height_anti p h.hp ⟨hy.1,hy.2.le⟩ ⟨d.pos d.a,d.middle.1.le⟩ hv
  have ht : ∀ x∈Ioc 0 (min v.i.h v.e.h), w.r x≤b.k/b.q := by
    intro x hx
    rw [hr]
    change z.n x ≤ index p
    by_contra! hx'
    have hneg := F_after h.hp hq hk hx'
    have hpos := h.raised hy.1 hn
    have he := (z.right x ⟨hx.1,hx.2.trans (min_le_right _ _)⟩).2
    have hh : x ≤ Saddle.height p d.lo := hx.2.trans (min_le_left _ _)
    have hh' : Saddle.height p (z.n x) < Saddle.height p y := he.trans_lt (hh.trans_lt he')
    rw [Saddle.height_eq p (by linarith)] at hh'
    linarith only [hh',hneg,hpos]
  exact hd.not_gt (w.narrow_duration ht v.common ha)

theorem projection (hg : G⊆upperHalfPlane) (hr : ReturnAt p.field G P r) (hd : 1≤deriv P r)
    (hm : p.field.eval m=0) (hx : p.A≤m.2) (hs : Surrounds G m) (hy : y∈Ioo 0 p.A) : 0<p.R y := by
  rcases lt_or_ge (N p y) 0 with hl|hl
  swap
  · exact h.short (by linarith [hy.1]) hy.2 hy.1.ne' hl
  obtain ⟨L,rfl,d,_⟩ := flights_of_return h.hp hg hr
  obtain ⟨_,⟨t,rfl⟩,hv⟩ := h.reaches hg hr hd hy hl
  obtain ⟨u⟩ := hor.nonempty_span L (hor_T p)
  have ht := u.lo t
  simp only [Perko.Chart.height] at ht
  exact (restoring_signs L h.hp.2.2.2 d.pos u m hs hm).1 y ⟨ht.trans hv,hy.2.trans_le hx⟩

end Chambers.Ascend.FullBox
