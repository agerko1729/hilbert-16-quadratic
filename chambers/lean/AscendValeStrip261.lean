import AscendValeRadar261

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

open ChamberWeakBound (label)
open Shelf (grade)
variable {L : ℝ} {A : Set Plane} {f : Coeff} {b : Bool}

theorem label_le (h : Mark p) (hl : 0≤L) : label p≤L ↔ tag p≤L^2 := by
  rw [value h,sq_le_sq₀ (label_pos h).le hl]

def strip (f : Coeff) (b : Bool) (A : Set Plane) (L : ℝ) : Set Patch :=
  {z | z.1∈A ∧ Gate f b (form z) ∧ tag (form z)≤L^2}
def channel (f : Coeff) (b : Bool) (A : Set Plane) (L : ℝ) : Set Patch :=
  {z | z∈strip f b A L ∧ Contact (form z)}

theorem Board.closed_strip (g : Board A L) : IsClosed (strip f b A L) := by
  rw [←closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hx
  have ha := g.compact.isClosed.mem_of_tendsto ht.fst_nhds (Eventually.of_forall fun n => (hz n).1)
  have hv := (g.bounds x.1 ha).1
  have he : Index (form x) := ⟨hv.low,hv.high,hv.ne,hv.force,hv.theta⟩
  have hk := Gate.closed (v:=form ∘ z) he ht (Eventually.of_forall fun n => (hz n).2.1)
  exact ⟨ha,hk,le_of_tendsto ((tag_cont hk.toMark.toArea).tendsto.comp ht)
    (Eventually.of_forall fun n => (hz n).2.2)⟩

theorem Board.retains (g : Board A L) : closure (channel f b A L)⊆strip f b A L :=
  closure_minimal (fun _ h=>h.1) g.closed_strip

theorem Board.bound (g : Board A L) : IsCompact (closure (channel f b A L)) := by
  apply g.compact_plate.of_isClosed_subset isClosed_closure
  apply closure_minimal _ g.compact_plate.isClosed
  rintro x ⟨⟨ha,hb,hd⟩,ht⟩
  exact covered hb.toMark ht ((label_le hb.toMark g.pos.le).mpr hd) (g.bounds _ ha).2 ha

theorem Contact.grows (h : Contact p) (hg : Mark p) : 0<grade p := by
  obtain ⟨x,hx,ht⟩ := h
  apply (grade_pos hg).mpr
  exact lt_of_le_of_ne hg.nonneg (fun e=> (hg.rises e.symm hx).not_ge ht)

def Selected (f : Coeff) (b : Bool) (p : Params) : Prop :=
  Gate f b p ∧ Contact p ∧ ∀ q : Params,Gate f b q → Contact q → angle q=angle p →
    tag q≤tag p → grade q≤grade p

theorem select (h : Gate f b p) (ht : Contact p)
    (hs : ∀ u,Gate f b u → angle u=angle p → Tight u) :
    ∃ q, Selected f b q ∧ angle q=angle p ∧ tag q≤tag p := by
  let A : Set Plane := {angle p}
  let L := label p
  let S := channel f b A L
  have g : Board A L := Board.one h.toMark
  have hu : code p∈S := ⟨⟨rfl,h,(value h.toMark).le⟩,ht⟩
  have hc : ContinuousOn (fun x=>grade (form x)) (closure S) :=
    fun _ hv => (grade_cont (g.retains hv).2.1.toMark.toArea.toIndex).continuousWithinAt
  obtain ⟨x,hx,hm⟩ := g.bound.exists_isMaxOn ⟨code p,subset_closure hu⟩ hc
  obtain ⟨he,hg,hh⟩ := g.retains hx
  have hi := hg.contact (hs _ hg he) ((ht.grows h.toMark).trans_le (hm (subset_closure hu)))
  refine ⟨form x,⟨hg,hi,?_⟩,he,hh.trans_eq (value h.toMark).symm⟩
  intro q hq hv hp hj
  have hy : code q∈S := ⟨⟨hp.trans he,hq,hj.trans hh⟩,hv⟩
  exact hm (subset_closure hy)

end Chambers.Ascend.Basin.Vale
