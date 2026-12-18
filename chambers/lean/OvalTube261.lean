import OvalEnter261

/-! Compactness of the path of limiting quartics yields a single
    strictly positive displacement of the entire path. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Fact.Shape
variable {i : Bool} {u v : Shape} {b c : ℝ}

theorem Rim.tube (hu : Rim i u) (hv : Rim i v) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), JoinedIn U (u.F (u.step i d)) (v.F (v.step i d)) := by
  let P := Shape.bend i u v
  let F := fun d t => (P t).F ((P t).step i d)
  have hg : ∀ᶠ d in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, t ∈ Icc (0:ℝ) 1 → 0<d → F d t ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h : Motion (fun z : Plane => P z.2) (0,t) := hu.motion hv continuousAt_snd ht
    have he := h.enter continuousAt_fst rfl (hu.bend hv ht)
    filter_upwards [he] with z hz ht hd
    exact (hz (hu.bend hv ht) hd).reg
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hd hs
  have hc : ContinuousOn (F d) (Icc 0 1) := by
    intro t ht
    have hm : Motion P t := hu.motion hv continuousAt_id ht
    exact (hm.field (hm.step continuousAt_const)).continuousWithinAt
  apply JoinedIn.ofLine hc (by simp [F,P]) (by simp [F,P])
  rintro _ ⟨t,ht,rfl⟩
  exact hd t ht ht hs

theorem Region.join_edge (h : Region i u b) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), JoinedIn U (u.F b) (u.F (u.step i d)) := by
  cases i
  · have hs : b<0 := h.sign
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hs)] with d hd
    exact h.toStrip.up (neg_neg_of_pos hd.1) (by change b ≤ -d;linarith only [hd.2])
  have hs : u.edge<b := max_lt_iff.mpr ⟨h.sign,h.first⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs)] with d hd
  exact (h.toStrip.down (lt_add_of_pos_right _ hd.1) (by linarith only [hd.2]) h.alone).symm

theorem Region.join (h : Region i u b) (k : Region i v c) : JoinedIn U (u.F b) (v.F c) := by
  obtain ⟨d,hd,hd',hp⟩ := (h.join_edge.and (k.join_edge.and (h.rim.tube k.rim))).exists
  exact hd.trans (hp.trans hd'.symm)

theorem Strip.bridge (h : u.Strip 0) (hr : u.F 0 ∈ U) (i : Bool) :
    ∃ b, Region i u b ∧ JoinedIn U (u.F 0) (u.F b) := by
  have hu : Rim i u := h.rim (fun _ => le_rfl)
  have hc : Continuous (fun d => u.F (u.step i d)) := by
    have hh : Continuous (fun d => u.step i d) := by cases i <;> simp [step] <;> fun_prop
    exact u.cont.comp hh
  have he : u.step i 0=0 := hu.begin.trans (max_eq_left h.first.le)
  have hl := (Duet.Hyper.near_join hr)
  have ht := hc.tendsto 0
  rw [he] at ht
  obtain ⟨d,hd,hj⟩ := (hu.enter.and ((ht.eventually hl).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,hd,hj⟩
end Chambers.Fence.Fact.Shape
