import AscendValeWall261
import AscendValeTag261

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
variable {b : Bool} {f : Coeff} {d : Base}
def Seat (p : Params) (b : Bool) (d : Base) : Prop :=
  side p b ∨ ∃ v,Crash p v ∧ signed b (speed p v d)

theorem side_unique {b' : Bool} (hs : side p b) (ht : side p b') : b=b' := by
  cases b <;> cases b'
  · rfl
  · obtain ⟨x,hx,h⟩ := hs
    exact (h.not_ge (ht x hx).le).elim
  · obtain ⟨x,hx,h⟩ := ht
    exact (h.not_ge (hs x hx).le).elim
  rfl

theorem Gate.station (h : Gate f b p) (hs : SimpleZeros (model p)) : side p b := by
  have he : ∃ a,side p a := by
    rcases h.ne.lt_or_gt with hq|hq
    · refine ⟨false,0,⟨le_rfl,zero_le_one⟩,?_⟩
      have hp := h.toMark.toArea.pos
      have hk := h.toMark.toArea.t_pos
      simp only [well,zero_pow (by decide : 4≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
        mul_zero,sub_zero,zero_add,FourCycles.Confinement.c₂]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq (sq_pos_of_pos hp)) (sq_pos_of_pos hk)
    exact h.toMark.toArea.choose_side hq hs
  obtain ⟨a,ha⟩ := he
  obtain ⟨x,hx,h₀⟩ := mem_closure_iff_nhds.mp h.enters _ (side_cont h.toMark.toArea.toIndex ha)
  rwa [side_unique hx h₀.2.2] at ha

theorem Gate.seats_up (h : Gate f b p) (hg : 0<grade p) :
    ∃ i∈Ico (0:ℝ) 1, Seat p b (wind p i) := by
  by_cases he : SimpleZeros (model p)
  · exact ⟨0,⟨le_rfl,zero_lt_one⟩,.inl (h.station he)⟩
  obtain ⟨v,c⟩ := h.toMark.toArea.crash h.toMark.zero h.toMark.toArea.pos h.toMark.positive he
  obtain ⟨i,hi,ht⟩ := choose_up (b:=b) h.toMark c hg
  exact ⟨i,hi,.inr ⟨v,c,ht⟩⟩

theorem Gate.seats_down (h : Gate f b p) (hg : 0<grade p) :
    ∃ i : ℝ, 0 ≤ i ∧ (b=false ∨ SimpleZeros (model p) → 1 < i) ∧ Seat p b (-wind p i) := by
  by_cases he : SimpleZeros (model p)
  · exact ⟨2,by norm_num,by norm_num,.inl (h.station he)⟩
  obtain ⟨v,c⟩ := h.toMark.toArea.crash h.toMark.zero h.toMark.toArea.pos h.toMark.positive he
  obtain ⟨i,hi,hs,ht⟩ := choose_down (b:=b) h.toMark c hg
  exact ⟨i,hi,fun h' => hs (h'.resolve_right he),.inr ⟨v,c,ht⟩⟩

theorem Seat.maintains (h : Seat p b d) (hg : Area p) (ht : Tangent p d) :
    ∀ᶠ z in 𝓝 (code p,(0:ℝ)), 0<z.2 → (z.1=code p ∨ side (form z.1) b) →
      side (form (forward d z.1 z.2)) b := by
  rcases h with h|⟨v,c,h⟩
  · have he := side_cont hg.toIndex h
    rw [←start d (code p)] at he
    filter_upwards [(forward_reg d (code p,0)).continuousAt.eventually he] with z hz _ _ using hz
  have hf := well_D p v (travel ht) (by rw [stay])
  have hc : HasDerivAt (fun t => well (form (forward d (code p) t)) v) (speed p v d) 0 := hf
  simpa only [start] using forward_side hg c (forward_reg d (code p,0)) (start d (code p)) hc h

end Chambers.Ascend.Basin.Vale
