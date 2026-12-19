import SkiesMiddlePace261

/-! Transport a trapping closed curve from the smaller
outer root to the larger along the trace-zero saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Stretch
open Chambers.Affine Wheel Trine
variable {w z : Data} {K : Set Plane} {p : Plane}
def region (w : Data) := {p∈well w | (hi w).leg (p+w.q)<0}
theorem region_base (h : w.Roots) : (0:Plane)∈region w := by
  refine ⟨at_zero h,?_⟩
  rw [zero_add]
  simpa only [hi,neg_one_mul,neg_pos] using (hi w).main h
theorem region_inside (h : w.Roots) (hg : Guard (core w) K) (hr : K⊆region w) :
    closure (inner K)⊆region w := by
  intro p hp
  rcases (hg.closure_cases hp) with hp|hp
  swap;exact hr hp.1
  by_cases hn : p=0
  · rw [hn];exact region_base h
  obtain ⟨r,hr',he⟩ := hg.point hn
  have hs : 1<r := lt_of_not_ge fun s=>hp r ⟨hr'.le,s⟩ he.1
  obtain ⟨hu,hk⟩ := hr he.1
  obtain ⟨hv,hv'⟩ := region_base h
  refine ⟨?_,?_⟩
  · change 1/w.B<r*p.2+1/w.C at hu
    change 1/w.B<0+1/w.C at hv
    change 1/w.B<p.2+1/w.C
    apply lt_of_mul_lt_mul_left _ hr'.le
    linarith only [hu,mul_lt_mul_of_pos_left hv (sub_pos.mpr hs)]
  apply neg_of_mul_neg_right _ hr'.le
  have hi : r*(hi w).leg (p+w.q)=(hi w).leg (r • p+w.q)+(r-1)*(hi w).leg (0+w.q) := by
    unfold Mast.leg Mast.arc Mast.edge;dsimp;ring
  rw [hi]
  exact add_neg hk (mul_neg_of_pos_of_neg (sub_pos.mpr hs) hv')
theorem region_bound (h : w.Roots) (hp : p∈region w) :
    speed w p≤G w (Z w p)*(w.A-Z w p) := by
  have hh := hp.2
  have he (U X:ℝ) (hx:X≠0) : (hi w).leg ((U-X,1/X):Plane)=U-G w X*(w.A-X) := by
    unfold hi Mast.leg Mast.arc Mast.edge G;dsimp;field_simp;ring
  rw [←rep hp.1,point_add,he _ _ (Z_pos h p).ne'] at hh
  exact (sub_neg.mp hh).le

theorem guard_region (h : w.Roots) (hv : Wake w) :
    ∃ K, Guard (core w) K ∧ (∀p∈rim K,vel (core w) p≠0) ∧ closure (inner K)⊆region w := by
  obtain ⟨H,hH⟩ := hv
  have ht : Turns w := by simpa only [Turns,Node.Focus,trace_jac,determinant_jac] using hH.focus
  have hk := hH.push (move h)
  rw [act_id,add_neg_cancel] at hk
  have hh := periodic_guard (core_rotor h ht) (h.marked.2.1.2.trans_eq (track h).2.symm) hk.orbit hk.around
  refine ⟨_,hh,?_,region_inside h hh ?_⟩
  · obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hk.orbit
    rw [←lift_eq he]
    rintro p ⟨⟨t,rfl⟩,_⟩
    exact hz.toTrajectory.affine_moving (hz.interior t).ne'
  rintro _ ⟨x,hx,rfl⟩
  have hp : place Id2 (-w.q) x+w.q=x := by simp [place,act_id,add_assoc]
  have hy := h.middle_need hH hx
  rw [←hp] at hy
  refine ⟨?_,?_⟩
  · change 1/w.B<(place Id2 (-w.q) x).2+1/w.C
    rw [Data.zenith] at hy ⊢
    exact hy
  rw [hp]
  simpa only [hi,neg_one_mul,neg_pos] using (hi w).circle_sign h hH hx
namespace Wide
variable (h : Wide w z)
include h
theorem bend (hv : Wake w) : ∃K,Nonempty (Bend (core z) (core w) K) := by
  obtain ⟨K,hK,hN,hR⟩ := guard_region h.early hv
  refine ⟨K,⟨back w z,forward w z,back_zero h.early,h.bcont,h.fcont,h.undo,hK,hN,?_,?_,?_⟩⟩
  · intro y hy t ht hp
    have hh : affine (y t)∈well w := (hR (Guard.rim_closure hp)).1
    filter_upwards [(hy.affine_rate ht.ne').continuousAt.eventually_mem (open_well.mem_nhds hh)] with u hu
    exact h.smooth hy (hy.height_pos ht u) hu
  · intro y hy t ht hp
    have hh := hR hp
    rw [(h.moves hy ht hh.1).deriv]
    have hu := h.compare (Z_pos h.early _) (Z_le h.early _) (region_bound h.early hh) ht.le
    rw [rep hh.1] at hu
    exact hu
  rintro _ ⟨q,hq,rfl⟩ hn s he
  have hp : q≠0 := by rintro rfl;exact hn (forward_zero h.early)
  apply h.pull (hR hq).1 _ he
  rcases hK.closure_cases hq with hh|hh
  · exact hK.positive hh hp
  exact (hK.moving hh).resolve_right (hN _ hh)

theorem carries (hv : Wake w) (hf : Turns z) (ht : 0<tr z.f z.q) (hu : 0<test z) : Wake z := by
  obtain ⟨K,⟨b⟩⟩ := h.bend hv
  have hh := body h.late hu hf ht
  obtain ⟨G,hG⟩ := b.runs hh.rotor hh.positive hh.trace hh.finite
  have he := (move h.late).conjugacy.symm.periodic hG
  exact ⟨_,he,wraps h.late hf _ he,h.late.zn.2.1⟩
end Wide
end Chambers.Skies.Median.Stretch