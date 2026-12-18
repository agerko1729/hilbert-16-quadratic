import SkiesPicture261
import DuplexCover261

/-! Exhaustive reduction of the one-nest profiles with
leading degree two and three positive-index zeros. -/
open Set Function
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Chart
variable {x y : Family} {i j : Bool×Bool} {w z : Trine.Data} {m : Plane}

structure Reached (x : Family) (i : Bool×Bool) (w : Trine.Data) (m : Plane) : Prop where
  roots : w.Roots
  joined : JoinedIn U (orient i x.val) w.f
  suitable : Suitable i w.f m
  size : sizes w.f m = sizes x.val 0

theorem Pop.reaches (h : Pop x) : ∃i w m,Reached x i w m := by
  obtain ⟨w,i,hw,hj⟩ := h.regular x.2.1
  obtain ⟨m,hm,he⟩ := marked hj
  have hc := Fence.Parity.count_join hj
  have hi := congrArg Prod.fst (sizes_orient i x.val 0)
  have hv : (sizes w.f m).1=(sizes x.val 0).1 := hc.symm.trans hi
  exact ⟨i,w,m,hw,hj,hm,Prod.ext hv (he.symm.trans (hv.trans x.2.2.2.2.2.2))⟩

namespace Reached
variable (h : Reached x i w m)
include h
theorem regular : w.f∈U := h.joined.target_mem
theorem occ : occupied w.f m := h.suitable.occ
theorem one : equalCounts (sizes w.f m) := h.size.symm ▸ x.2.2.2.2.2.2
theorem link {p : Plane} (g : Reached y j z p) (hu : JoinedIn U w.f z.f) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := same ((h.joined.trans hu).trans g.joined.symm)
theorem source (hp : 0<tr w.f m) : profile x=profile w.f := by
  have hh := h.suitable.time
  have he := Duet.joined_profile h.joined
  rw [tr_orient] at hh
  rcases i with ⟨(_|_),(_|_)⟩
  · exact he
  · simpa [orient,SecWeak.profile_flip] using he
  all_goals simp at hh;exact (hp.not_gt hh).elim

theorem sink (hp : tr w.f m<0) : profile x=Node.swapSign (profile w.f) := by
  have hh := h.suitable.time
  have he := Duet.joined_profile h.joined
  rw [tr_orient] at hh
  rcases i with ⟨(_|_),(_|_)⟩
  · simp at hh;exact (hp.not_gt hh).elim
  · simp at hh;exact (hp.not_gt hh).elim
  all_goals have hu : profile (-x.val)=profile w.f := by simpa [orient,SecWeak.profile_flip] using he
            simpa [hu] using Node.neg_profile (-x.val)

theorem single {t : ℝ} (hs : Tests.Signed (field w.f) m t) : sizes x 0=(1,1) := by
  have he : (sizes w.f m).2=1 := le_antisymm (encard_le_one_iff_subsingleton.mpr hs.1)
    (one_le_encard_iff_nonempty.mpr h.occ)
  rw [←h.size]
  exact Prod.ext (h.one.trans he) he

theorem locus : m=w.p ∨ m=w.q ∨ m=w.r :=
  h.roots.marks (occupied_focus h.occ).1 (by linarith only [(occupied_focus h.occ).2,sq_nonneg (tr w.f m)])

end Reached

def Middle (x : Family) := ∃i w,Reached x i w w.q
def West (x : Family) (easy : Bool) := ∃i w,Reached x i w w.p ∧ (if easy then w.U₂ w.v<0 else 0<w.U₂ w.v)
def East (x : Family) (easy : Bool) := ∃i w,Reached x i w w.r ∧ (if easy then 0<w.d else w.d<0)

theorem Pop.cases (h : Pop x) : Middle x ∨ West x true ∨ West x false ∨ East x true ∨ East x false := by
  obtain ⟨i,w,m,hh⟩ := h.reaches
  rcases hh.locus with rfl|rfl|rfl
  · have he := trace_ne_zero hh.regular _ hh.roots.marked.2.2.1 hh.roots.marked.2.2.2
    rcases lt_or_gt_of_ne (hh.roots.tv.symm.trans_ne (mul_ne_zero hh.roots.v.ne' he)) with hs|hs
    · exact .inr (.inl ⟨i,w,hh,hs⟩)
    exact .inr (.inr (.inl ⟨i,w,hh,hs⟩))
  · exact .inl ⟨i,w,hh⟩
  have he := trace_ne_zero hh.regular _ hh.roots.marked.1.1 hh.roots.marked.1.2
  rcases lt_or_gt_of_ne (hh.roots.tp.symm.trans_ne (mul_ne_zero hh.roots.posA.ne' he)) with hs|hs
  · exact .inr (.inr (.inr (.inr ⟨i,w,hh,hs⟩)))
  exact .inr (.inr (.inr (.inl ⟨i,w,hh,hs⟩)))

theorem East.join (h : East x true) (g : East y true) : ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨i,w,h,he⟩ := h
  obtain ⟨j,z,g,hr⟩ := g
  exact h.link g (h.roots.east_join g.roots he.le (Binest.occ_present h.occ) hr.le (Binest.occ_present g.occ)
    h.regular g.regular)

theorem West.join (h : West x true) (g : West y true) : ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨i,w,h,he⟩ := h
  obtain ⟨j,z,g,hr⟩ := g
  exact h.link g (h.roots.west_join g.roots (Binest.occ_present h.occ) he.le (Binest.occ_present g.occ) hr.le
    h.regular g.regular)

end Chambers.Skies