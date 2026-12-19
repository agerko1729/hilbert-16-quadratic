import AscendValeLaunch261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Shelf (grade)
variable {f : Coeff} {b : Bool} {i : ℝ}
theorem ascends (h : Mark p) (hi : i∈Ico (0:ℝ) 1) (hg : 0<grade p) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      grade p<grade (move p (wind p i) s) ∧ tag (move p (wind p i) s)<tag p := by
  have hp := h.theta.trans h.toArea.back
  have hn := powers h hi.1 hg
  have h₁ := sub_pos.mpr hi.2
  have hx := X_pos h.toArea
  have he : shrink p i<0 := by
    rw [shrink,neg_mul,neg_mul,neg_mul,neg_div,neg_neg_iff_pos];positivity
  simpa only [stay] using (rose (grade_D h hi.1) (lift_surge h ⟨hi.1,hi.2.le⟩ hg)).and (fell (tag_D h hi.1) he)

theorem descends (h : Mark p) (hi : 1 < i) (hg : 0<grade p) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), tag (move p (-wind p i) s)<tag p := by
  have h₀ := (zero_lt_one.trans hi).le
  have hp := h.theta.trans h.toArea.back
  have hn := powers h h₀ hg
  have h₁ := sub_pos.mpr hi
  have hx := X_pos h.toArea
  have he : 0<shrink p i := by
    rw [shrink,show -2*p.β*(1-i)=2*p.β*(i-1) by ring];positivity
  have hd := (tag_D h h₀).comp_of_eq (0:ℝ) (hasDerivAt_neg 0) (neg_zero).symm
  have hh := fell hd (mul_neg_of_pos_of_neg he (by norm_num))
  simpa only [Function.comp_apply,neg_zero,←reverse,stay] using hh

def Held (f : Coeff) (b : Bool) (p : Params) := ∀ u,Gate f b u → angle u=angle p → Tight u

theorem held_pos (hq : 0<p.q) : Held f b p := by
  intro u _ hu
  have ht : u.q=p.q := congrArg Prod.fst hu
  exact positive_tight (ht.symm ▸ hq)

theorem Selected.stuck (h : Selected f b p) (ht : Held f b p) (hi : i∈Ico (0:ℝ) 1) :
    ¬Course f b p (wind p i) := by
  intro he
  have hg := h.2.1.grows h.1.toMark
  obtain ⟨s,⟨hv,_⟩,hh,hs⟩ := (he.and (ascends h.1.toMark hi hg)).exists
  exact hh.not_ge (h.2.2 _ hv (hv.contact (ht _ hv rfl) (hg.trans hh)) rfl hs.le)

theorem Selected.blocked (h : Selected f b p) (ht : Held f b p) : ¬Breach p (vertex p) := by
  intro he
  obtain ⟨i,hi,hv⟩ := h.1.seats_up (h.2.1.grows h.1.toMark)
  exact h.stuck ht hi (available h.1 he (tangent h.1.toMark i) hv)

end Chambers.Ascend.Basin.Vale
