import WallBoth261
import DualLower261

/-! The sign of the angular cubic on the rotated secant to
the other occupied mark is invariant on each two-nest
source component. It separates the two matching profiles. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dual
open Chambers.Affine
variable {s : ℝ}
abbrev Fields (s : ℝ) := sourceFields s unequalCounts

def other (x : Fields s) : Plane := (second_mark x.2.2.2.2.2.2).choose

theorem other_spec (x : Fields s) : other x ≠ 0 ∧ occupied x (other x) :=
  (second_mark x.2.2.2.2.2.2).choose_spec

theorem other_eq (x : Fields s) {v : Plane} (hv : v ≠ 0) (ho : occupied x v) : other x = v := by
  by_contra! hn
  have ht := opposite (other_spec x).2 ho hn
  have hh : (jac x 0).1.2 < 0 := by simpa [wedge,act] using x.2.2.2.2.1 (1,0) (by simp)
  have hp := opposite (other_spec x).2 x.2.2.2.2.2.1 (other_spec x).1
  have hq := opposite ho x.2.2.2.2.2.1 hv
  exact ht.not_ge (mul_pos (pos_of_mul_neg_left hp hh.le) (pos_of_mul_neg_left hq hh.le)).le

theorem other_cont : Continuous (other (s:=s)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hf := x.2.1
  let p := other x
  have hp := other_spec x
  have hz := (occupied_focus hp.2).1
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections (regular_of_mem hf) (simple_of_mem hf)
  have hh := hb p hz
  have ht : Tendsto (fun y : Fields s => b p y) (𝓝 x) (𝓝 p) := by
    have ht := hh.continuous.tendsto.comp (continuous_subtype_val.tendsto x)
    rwa [hh.start] at ht
  have hc : Tendsto (fun y : Fields s => (y.val,b p y)) (𝓝 x) (𝓝 (x.val,p)) :=
    (continuous_subtype_val.tendsto x).prodMk_nhds ht
  have hs := Capture.mark_constant hf hz
  apply ht.congr'
  filter_upwards [(continuous_subtype_val.tendsto x).eventually hbij,hc.eventually hs,
    ht.eventually (eventually_ne_nhds hp.1)] with y hy hm hn
  have he : sizes y (b p y) = sizes x p := hm (hy.1 hz)
  have ho : occupied y (b p y) := occupied_iff.mpr (by rw [he]; exact occupied_iff.mp hp.2)
  exact (other_eq _ hn ho).symm

def test (x : Fields s) := ang x (act (jac x 0) (other x))

theorem continuous_test : Continuous (test (s:=s)) := by
  have h : Continuous (fun w : Coeff × Plane => ang w.1 (act (jac w.1 0) w.2)) := by
    unfold ang hom act jac
    fun_prop
  exact h.comp (continuous_subtype_val.prodMk other_cont)

theorem test_nonzero (x : Fields s) : test x ≠ 0 := by
  have ht : 0 < tr x 0 := by rw [x.2.2.2.1.2]; norm_num
  exact Wall.dual_ne x.2.2.2.2.1 x.2.2.2.2.2.1 (other_spec x).2 (other_spec x).1 ht

theorem test_constant : IsLocallyConstant (fun x : Fields s => 0 < test x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  rcases lt_or_gt_of_ne (test_nonzero x) with h|h
  · filter_upwards [continuous_test.continuousAt.eventually_lt_const h] with y hy
    exact propext (iff_of_false hy.not_gt h.not_gt)
  filter_upwards [continuous_test.continuousAt.eventually_const_lt h] with y hy
  exact propext (iff_of_true hy h)

theorem invariant {x y : Fields s} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    0 < test x ↔ 0 < test y :=
  Iff.of_eq (test_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent)

theorem Test.witness {a b c : ℝ} {q : Profile} (h : Test a b c q) (he : Dual.sign q = s) :
    ∃ y : Fields s, Hopf.row y = (q,2,1) ∧ (0 < test y ↔ 0 < b) := by
  obtain ⟨t,hu,ht,_,hc,hq,hn,hn'⟩ := h.near.exists
  let f := move a b c t
  have hs : sigma f = s := (congrArg Dual.sign hq).trans he
  have hsize : sizes (center f 0) 0 = (2,1) := (sizes_center ht).symm.trans hn
  have hj := center_joined hu ht
  have hm : center f 0 ∈ Fields s := by
    refine ⟨hj.target_mem,(sigma_joined hj).symm.trans hs,
      center_spec (traces_move a b c t).1 ht,hc.center ht,?_,?_⟩
    · exact occupied_iff.2 (by rw [hsize]; norm_num)
    rw [hsize]
    norm_num [unequalCounts]
  let y : Fields s := ⟨_,hm⟩
  have hr : Hopf.row y = (q,2,1) :=
    Prod.ext ((profile_eq (mk_eq_of_joined hj.joined_subtype)).symm.trans hq) hsize
  let k := (tr f 0)⁻¹
  have hk : 0 < k := inv_pos.mpr ht
  have hy : y.val = k • f := by simp [y,k,Affine.center,change_id]
  have hs' : sizes y.val second = (2,1) := by
    rw [hy,←sizes_scale hk.ne']
    exact hn'
  have hother : other y = second :=
    other_eq y (by simp [second,Prod.ext_iff]) (occupied_iff.2 (by rw [hs']; norm_num))
  have htest : test y = k^4*b := by
    rw [test,hother,hy]
    simp [ang,act,jac,hom,f,move,second]
    ring
  exact ⟨y,hr,by rw [htest,mul_pos_iff_of_pos_left (pow_pos hk _)]⟩

end Chambers.Dual
