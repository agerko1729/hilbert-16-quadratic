import BautinCarrier261
import UnfoldGerm261
import Interior261
import WheelSeparate261
import AffineCycle261

/-! Three entire bands of the third-order locus and the unique
regular splitting component attached to each. -/
open Set Filter
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
open BautinBands (T J Row canonical canonicalBand)
variable {a : Plane} {i : Row} {z : Mark}

theorem interior_absent (ha : a∈BautinBands.canonical) (ht : 0<T a.1 a.2)
    {N : Network (F a)} (hi : N.Interior) : False := by
  have h := (good_iff a ha.1).mpr ha
  obtain ⟨p,K,hp,hd,hK,_⟩ := Wheel.anchored_network hi h.2 h.1 (origin a).1
    (by rw [(origin a).2.2.1];norm_num)
  rw [Node.Focus,trace_jac,determinant_jac,←field_trace,←field_det] at hd
  have hz := unique_focus ht ⟨(field_eval _ _).trans hp,hd⟩
  exact canonical_missing ha _ (hz ▸ hK)

theorem low_leading (ht : a.1<J (T a.1 a.2) ∨ 3/4<T a.1 a.2) : leadingTag (F a)≠2 := by
  have hr := (BautinBands.tests a.1 a.2).2.2
  rw [←leading] at hr
  change (if leadResultant (F a)<0 then
    if Binary.orient a.1 (2*a.2) (1-a.1) a.2 (5-2*a.1) (-a.2) < 0 then (-2:ℤ) else 2 else 0)≠2
  rcases ht with h|h
  · rw [ite_eq_right (by linarith : ¬leadResultant (F a)<0)];norm_num
  have hs : Binary.orient a.1 (2*a.2) (1-a.1) a.2 (5-2*a.1) (-a.2)<0 := by
    unfold T at h
    unfold Binary.orient
    linarith
  rw [ite_eq_left hs]
  split <;> norm_num

theorem clean_from_canonical (hz : z ∈ Weak) (ht : 0<T (data z).1.1 (data z).1.2)
    (hc : ¬circuit (F (data z).1)) : Hopf.Clean z.1 z.2 := by
  have hg := hz.2.2.2.2.2.2.2
  refine ⟨hz.1,hz.2.2.1,hz.2.1,hg.2,hg.1,?_,fun _ _ h => blank hz ht _ h.projects,
    fun p hp _ ht => weak_only hz p hp ht⟩
  obtain ⟨hd,he⟩ := data_chart hz
  rw [←he]
  generalize data z = y at hd hc ⊢
  rcases y with ⟨a,x,r,k,w,p⟩
  obtain ⟨ha,hx,_,hk,hw,_⟩ := hd
  change x ≠ 0 at hx
  change k < 0 at hk
  change 0 < w at hw
  have hs := build_spec (p:=p) (r:=r) (w:=w) (C:=mode a x) hk.ne
  have hm := normal_push a hx hw.ne'
  intro h
  have h' := hm.orbital.carry_circuit (hs.inverse.orbital.carry_circuit h)
  exact hc (by simpa [hw.ne'] using scale_circuit (inv_pos.mpr hw) h')

theorem low_clean (hz : z ∈ Weak) (ht : 0<T (data z).1.1 (data z).1.2)
    (hl : leadingTag (F (data z).1)≠2) : Hopf.Clean z.1 z.2 := by
  apply clean_from_canonical hz ht
  intro he
  have ha : (data z).1∈BautinBands.canonical := (data_chart hz).1.1
  obtain ⟨N⟩ := network_of_circuit he
  exact interior_absent ha ht (N.interior ((good_iff _ ha.1).mpr ha).1 hl)

def Low (i : Row) := i=.three ∨ i=.five ∨ i=.seven

theorem Low.tests (hi : Low i) (ha : a∈canonicalBand i) : 0<T a.1 a.2 ∧ leadingTag (F a)≠2 := by
  obtain ⟨_,hb,_,hu⟩ := ha
  rcases hi with rfl|rfl|rfl
  · exact ⟨hb.1,low_leading (.inl ((lt_min_iff.mp (lt_min_iff.mp hu).2).1))⟩
  · exact ⟨lt_trans (by norm_num : (0:ℝ)<1/2) hb.1,low_leading (.inl (lt_min_iff.mp hu).2)⟩
  exact ⟨lt_trans (by norm_num : (0:ℝ)<3/4) hb,low_leading (.inr hb)⟩

theorem Low.clean (hi : Low i) (hz : z∈region i) : Hopf.Clean z.1 z.2 := by
  obtain ⟨ha,hb⟩ := (region_iff _ _).mp hz
  exact low_clean ha (hi.tests hb).1 (hi.tests hb).2

theorem Low.germ (hi : Low i) (hz : z∈region i) : PathGerm (Hopf.side 1 3) z := by
  have h := ((region_iff _ _).mp hz).1
  exact (hi.clean hz).three_germ h.2.2.2.2.1 h.2.2.2.2.2.1 (by rw [mul_one];exact h.2.2.2.2.2.2.1)

theorem Low.unique (hi : Low i) {x y : Hopf.side 1 3} {p q : Mark}
    (hp : p∈region i) (hq : q∈region i)
    (hx : Access (Hopf.side 1 3) (Hopf.side 1 3) x p)
    (hy : Access (Hopf.side 1 3) (Hopf.side 1 3) y q) :
    ConnectedComponents.mk x=ConnectedComponents.mk y :=
  wall_selection (connected i).isConnected.isPreconnected Subset.rfl (fun _ h => hi.germ h)
    hp hq (hx.selects Subset.rfl (hi.germ hp)) (hy.selects Subset.rfl (hi.germ hq))

end Chambers.Bautin
