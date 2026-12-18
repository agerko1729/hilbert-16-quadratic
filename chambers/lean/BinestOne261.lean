import BinestGuard261
import BinestThree261

/-! Every point of the enlarged sector has a path to
simultaneous weak trace, preserving both discrete signs. -/
open Set
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine

@[fun_prop] theorem cont_mk_at {T : Type*} [TopologicalSpace T] {q A X B Y : T → ℝ} {t : T}
    (u : ContinuousAt q t) (a : ContinuousAt A t) (x : ContinuousAt X t)
    (b : ContinuousAt B t) (y : ContinuousAt Y t) :
    ContinuousAt (fun s => mk (q s) (A s) (X s) (B s) (Y s)) t := by
  have hm : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by fun_prop
  exact hm.continuousAt.comp (u.prodMk (a.prodMk (x.prodMk (b.prodMk y))))

def Same (w z : Data) := (w.q<0 ↔ z.q<0) ∧ (w.P<0 ↔ z.P<0)
theorem Same.trans {a b c : Data} (h : Same a b) (he : Same b c) : Same a c :=
  ⟨h.1.trans he.1,h.2.trans he.2⟩
theorem Same.symm {a b : Data} (h : Same a b) : Same b a := ⟨h.1.symm,h.2.symm⟩

variable {w : Data}
theorem Roots.roll_end (hr : w.Roots) (hq : w.q < 0) : (w.roll w.target).rise=(w.roll w.target).fall := by
  let c := w.target
  let z := w.roll c
  have he := hr.map_pos (t:=1) ⟨zero_le_one,le_rfl⟩
  rw [one_mul] at he
  obtain ⟨hn,he⟩ := he
  have hp := roll_push hn he (hr.vpos hq hn he)
  have hb : z.Roots := hr.rolled hq hn he
  have ha : act (w.mat c) w.a+w.vec c = z.a := loc_a hn he hr
  have hh : tr z.wall z.a=0 := by
    rw [←ha,(hp.eigenvalues _).1]
    simpa using hr.shift_trace 1
  rw [wall,rateL _ hb.A.ne',div_eq_zero_iff] at hh
  have hu := hh.resolve_right hb.A.ne'
  unfold right left at hu
  have hv : (z.A+z.B)*(z.rise-z.fall)=0 := by linarith only [hu]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (add_pos hb.A hb.B).ne')

theorem Band.one_right (h : w.Band w.right) (hq : w.q<0) :
    ∃ v : Data, Same w v ∧ v.rise=v.fall ∧ JoinedIn side (w,w.right) (v,v.right) := by
  let z := fun t => w.roll (t*w.target)
  have hr := h.valid.roots
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hP := h.same_P hq ht
  have hn := (hr.map_pos ht).1
  rw [one_mul] at hP hn
  have he : Same w (w.roll w.target) :=
    ⟨iff_of_true hq (div_neg_of_neg_of_pos hq hn),by
      rcases mul_pos_iff.mp hP with hh|hh
      · exact iff_of_false hh.1.not_gt hh.2.not_gt
      exact iff_of_true hh.1 hh.2⟩
  refine ⟨_,he,hr.roll_end hq,?_⟩
  have hc : ContinuousOn z unitInterval := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have ha := (hr.map_pos ht).1.ne'
    unfold z Data.roll chord o v Data.h e j n
    unfold n at ha
    apply cont_mk_at <;> fun_prop (disch := assumption)
  have hL := hc.prodMk (continuous_right.comp_continuousOn hc)
  apply JoinedIn.ofLine hL (by simp [z,roll_zero _ hr]) (by simp [z])
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨h.roll hq ht,rfl⟩

theorem Band.either_right (h : w.Band w.right) :
    ∃ v : Data, Same w v ∧ v.rise=v.fall ∧ JoinedIn side (w,w.right) (v,v.right) := by
  rcases h.valid.shape with he|he
  · exact h.one_right he.1
  obtain ⟨v,hv,hh,hu⟩ := h.three_right he.1
  exact ⟨v,by simp [Same,P,hv],hh,hu⟩

theorem Band.to_weak {t : ℝ} (h : w.Band t) :
    ∃ v : Data, Same w v ∧ v.rise=v.fall ∧ JoinedIn slab (w,t) (v,v.right) := by
  rcases h.first with ⟨ha,he⟩|⟨ha,he⟩
  swap
  · obtain ⟨v,hv,hh,hu⟩ := ha.either_right
    exact ⟨v,hv,hh,he.trans (hu.mono side_slab)⟩
  have hb : w.swap.Band w.swap.right := by rw [swap_right];exact ha.swap
  obtain ⟨v,hv,hh,hu⟩ := hb.either_right
  refine ⟨v.swap,hv,hh.symm,he.trans ?_⟩
  have hd : v.right=v.left := by simp [right,left,hh]
  simpa only [mirror,swap_swap,swap_right,hd] using swap_path (hu.mono side_slab)
end Chambers.Binest.Data
