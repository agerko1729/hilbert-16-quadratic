import SkiesOrient261
import SecRow261

/-! Reading off the finite profile from the three traces. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Wheel Chart
variable {w : Data} (h : w.Roots)
include h

theorem pq : w.p≠w.q := fun he => (neg_lt_neg (h.hB.trans h.hA)).ne (congrArg Prod.fst he)
theorem pr : w.p≠w.r := fun he => ((neg_neg_of_pos h.posA).trans h.v).ne (congrArg Prod.fst he)
theorem qr : w.q≠w.r := fun he => ((neg_neg_of_pos h.hC).trans h.v).ne (congrArg Prod.fst he)
theorem all_marks : Chart.marks w.f={w.p,w.q,w.r} := by
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  refine ⟨fun hx=>h.marks hx.1 hx.2.le,?_⟩
  rintro (rfl|rfl|rfl)
  · exact h.marked.1
  · exact h.marked.2.1
  exact h.marked.2.2

theorem lead : leadingTag w.f=2 := by
  rcases h.chart.tags with a|a
  · rw [h.k_id] at a;exact (h.k.not_gt a.2.1).elim
  exact a.2.2

theorem count {n : ℕ} (hw : w.f∈U) (hs : (Zeros.sources w.f).ncard=n) :
    profile w.f=(3,1,n,3-n) := by
  have hi := Zeros.profile_index hw
  have ht := mark_count hw
  have hh := ncard_eq_three.mpr ⟨w.p,w.q,w.r,h.pq,h.pr,h.qr,h.all_marks⟩
  rw [h.lead] at hi
  rw [hh] at ht
  simp only [profile,Zeros.counts,Prod.mk.injEq]
  exact ⟨h.chart.infty.2,by omega,hs,by omega⟩

def bit (x : ℝ) : ℕ := if 0<x then 1 else 0
def cardSource (w : Data) := bit (tr w.f w.p)+bit (tr w.f w.q)+bit (tr w.f w.r)
omit h in
theorem bit_pos {x : ℝ} (hh : 0<x) : bit x=1 := if_pos hh
omit h in
theorem bit_neg {x : ℝ} (hh : x<0) : bit x=0 := if_neg hh.not_gt

theorem picture (hw : w.f∈U) : profile w.f=(3,1,cardSource w,3-cardSource w) := by
  apply h.count hw
  let T := fun p : Plane=>(if 0<tr w.f p then {p} else ∅ : Set Plane)
  have he (v x : Plane) : x∈T v ↔ x=v ∧ 0<tr w.f x := by
    by_cases hn : x=v
    · subst x;by_cases ht : 0<tr w.f v <;> simp [T,ht]
    by_cases ht : 0<tr w.f v <;> simp [T,ht,hn]
  have hh : Zeros.sources w.f=T w.p ∪ T w.q ∪ T w.r := by
    ext x
    have hi : x∈Zeros.sources w.f ↔ x∈Chart.marks w.f ∧ 0<tr w.f x := and_assoc.symm
    rw [hi,h.all_marks]
    simp only [mem_insert_iff,mem_singleton_iff,mem_union,he]
    tauto
  have hf (p : Plane) : (T p).Finite := (finite_singleton p).subset fun x hx=>(he _ _).mp hx |>.1
  have hd {p q : Plane} (hn : p≠q) : Disjoint (T p) (T q) := by
    rw [disjoint_left];exact fun x hx hy=>hn (((he _ _).mp hx).1.symm.trans ((he _ _).mp hy).1)
  have hv (p : Plane) : (T p).ncard=bit (tr w.f p) := by
    unfold T bit;split_ifs <;> simp
  rw [hh,ncard_union_eq ((hd h.pr).union_left (hd h.qr)) ((hf _).union (hf _)) (hf _),
    ncard_union_eq (hd h.pq) (hf _) (hf _),hv,hv,hv];rfl

theorem central (hc : occupied w.f w.q) : w.phase<0 ∧ tr w.f w.p<0 ∧ 0<tr w.f w.r := by
  have he : w.phase<0 := lt_of_not_ge (fun hv=>(occupied_focus hc).2.not_gt (h.inner (h.after_gate hv)).2)
  have hl := h.turn (-w.d)
  have hp := (hl.left_needs (hl.weak_west (add_neg_cancel _))).1
  rw [skew_phase] at hp
  have hr := h.turn (w.U₂ w.v)
  have ht : (w.skew (w.U₂ w.v)).U₂ (w.skew (w.U₂ w.v)).v=0 := by
    change (w.skew (w.U₂ w.v)).U₂ w.v=0
    rw [skew_rate,sub_self]
  have hq := (hr.right_needs (hr.weak_east ht)).1
  rw [skew_phase] at hq
  rw [h.west_sign,h.east_sign]
  exact ⟨he,div_neg_of_neg_of_pos (by linarith only [he,hp]) h.posA,div_pos (by linarith only [he,hq]) h.v⟩

end Chambers.Trine.Data.Roots