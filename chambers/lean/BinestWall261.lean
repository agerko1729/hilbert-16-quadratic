import BinestPath261
import TraceFrame261
import TraceLift261

/-! The trace wall carrying a cycle on one side and a
simple weak mark on the other can be used for either
choice of trace sign at the weak mark. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Data
variable {w : Data} {t d e : ℝ}

theorem Data.Band.fair (h : w.Band t) : TraceWall.Fair (w.F t) := by
  obtain ⟨hi,hl⟩ := w.inf h.valid
  have hs := w.simple h.valid.roots t
  have hm (p : Plane) := w.marks h.valid.roots (t:=t) (p:=p)
  apply TraceWall.fair hs hi (h.dual.no_neutral hm)
    (h.dual.no_circuit hs hi (show leadingTag (w.F t) ≠ 2 by simp [hl]) hm)
  intro u hu
  rcases hm u hu.1 hu.2.1 with rfl|rfl
  · exact right_ne_zero_of_mul (h.dual.top_first hu.2.2).ne
  exact right_ne_zero_of_mul (h.dual.bottom_first hu.2.2).ne'

def marks (x : S) : TraceWall.S := (send x,x.1.a,x.1.b)

theorem Data.Band.paired (h : w.Band t) (hd : d ≠ 0) (he : e ≠ 0)
    (ha : 0 ≤ d*tr (w.F t) w.a) (hb : 0 ≤ e*tr (w.F t) w.b) :
    Binest.marks (w,t) ∈ TraceWall.locus d e := by
  have hr := h.valid.roots
  refine ⟨w.simple hr t,(w.inf h.valid).1,h.fair,⟨h.dual.top.zero,ha,h.dual.top.det,hd⟩,
    ⟨h.dual.bottom.zero,hb,h.dual.bottom.det,he⟩,?_,fun _ hh => w.marks hr hh.1 hh.2.1⟩
  intro hh
  have hu := (w.sides hr)
  change w.a=w.b at hh
  rw [hh] at hu
  exact hu.2.not_ge hu.1.le

theorem marks_cont : ContinuousOn marks slab := by
  rintro ⟨w,t⟩ h
  have hr : w.Roots := h.valid.roots
  apply ContinuousAt.continuousWithinAt
  exact send_cont.continuousAt.prodMk
    ((hr.cont_a.comp (f:=Prod.fst) (x:=(w,t)) continuous_fst.continuousAt).prodMk
      (hr.cont_b.comp (f:=Prod.fst) (x:=(w,t)) continuous_fst.continuousAt))

theorem along {T : Type*} [TopologicalSpace T] {K : Set T} {a b : T} (f : T → ℝ)
    (hf : Continuous f) (hn : ∀ x ∈ K, f x ≠ 0) (h : JoinedIn K a b) (hp : 0<f a) :
    JoinedIn (K ∩ {x | 0<f x}) a b := by
  obtain ⟨γ,hγ⟩ := h
  refine ⟨γ,fun t => ⟨hγ t,?_⟩⟩
  change 0<f (γ t)
  by_contra! hg
  have hr : 0 ≤ (f ∘ γ) 0 := by simpa using hp.le
  obtain ⟨u,_,he⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ 0)
    (hf.comp γ.continuous).continuousOn ⟨hg,hr⟩
  exact hn _ (hγ u) he

theorem side_join {x y : S} (h : JoinedIn side x y) (hd : 0 < d*x.1.slope) (he : e ≠ 0) :
    JoinedIn (TraceWall.locus d e) (marks x) (marks y) := by
  have hn := left_ne_zero_of_mul hd.ne'
  have hs := along (fun v : S => d*v.1.slope) (by fun_prop)
    (fun v hv => mul_ne_zero hn (side_slab hv).valid.slope_ne) h hd
  apply (hs.map (marks_cont.mono (inter_subset_left.trans side_slab))).mono
  rintro _ ⟨⟨v,t⟩,⟨⟨hV,hT⟩,h'⟩,rfl⟩
  change t=v.right at hT
  subst t
  change v.Band v.right at hV
  change 0 < d*v.slope at h'
  apply hV.paired hn he
  · apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hV.valid.slope_ne)
    linarith only [mul_nonneg h'.le hV.traces.1]
  rw [v.rateR hV.valid.roots.B.ne',sub_self,zero_div,mul_zero]

theorem twin_join {x y : S} (h : JoinedIn twin x y) (hd : d ≠ 0) (he : e ≠ 0) :
    JoinedIn (TraceWall.locus d e) (marks x) (marks y) := by
  apply (h.map (marks_cont.mono (twin_side.trans side_slab))).mono
  rintro _ ⟨⟨v,t⟩,⟨⟨hV,hT⟩,h'⟩,rfl⟩
  change t=v.right at hT
  subst t
  change v.Band v.right at hV
  change v.rise=v.fall at h'
  apply hV.paired hd he
  · simp [v.rateL hV.valid.roots.A.ne',left,right,h']
  simp [v.rateR hV.valid.roots.B.ne']

theorem first_wall {v : Data} (h : w.Band w.right) (h' : v.Band v.right)
    (hs : Same w v) (hd : 0 < d*w.slope) (hd' : 0 < d*v.slope) (he : e ≠ 0) :
    JoinedIn (TraceWall.locus d e) (marks (w,w.right)) (marks (v,v.right)) := by
  obtain ⟨a,ha,hu,h₁⟩ := h.either_right
  obtain ⟨b,hb,hv,h₂⟩ := h'.either_right
  have ha' : a.Band a.right := h₁.target_mem.1
  have hb' : b.Band b.right := h₂.target_mem.1
  have ht := Simul.weak_path ha'.valid hb'.valid hu hv ((ha.symm.trans hs).trans hb)
  exact ((side_join h₁ hd he).trans (twin_join ht (left_ne_zero_of_mul hd.ne') he)).trans (side_join h₂ hd' he).symm
end Chambers.Binest
