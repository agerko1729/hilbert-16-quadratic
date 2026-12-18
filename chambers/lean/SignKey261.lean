import Spectrum261
import OrbitLayer261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Signs
open Chambers.Affine
variable {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop} {x y : sourceFields s Q}

def multi (x : sourceFields s Q) := 1 < (field x).cycles.encard

theorem multi.clean (h : multi x) : clean (x.val,0) := by
  have hf := x.2.1
  refine ⟨fun he => no_event hf (.inr (.inl he)),fun u hu => ?_⟩
  exact mul_ne_zero (no_repeated_direction hf hu.1 hu.2)
    (aux_ne hf x.2.2.2.1.1 x.2.2.2.2.1 h hu.1 hu.2)

open Classical in
def key (x : sourceFields s Q) : Code := if multi x then code (x.val,0) else (∅,∅)

theorem local_multi (x : sourceFields s Q) : ∀ᶠ y in 𝓝 x, multi y ↔ multi x := by
  filter_upwards [(continuous_subtype_val.tendsto x).eventually
    ((Capture.upper _ x.2.1).stable x.2.1)] with y hy
  unfold multi; rw [hy]

theorem constant : IsLocallyConstant (key (s:=s) (Q:=Q)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  by_cases h : multi x
  · have hc : Continuous (fun z : sourceFields s Q => (z.val,(0:Plane))) :=
      continuous_subtype_val.prodMk continuous_const
    filter_upwards [local_multi x,(hc.tendsto x).eventually h.clean.near] with y hy ht
    simp only [key,ite_eq_left h,ite_eq_left (hy.mpr h),ht]
  filter_upwards [local_multi x] with y hy
  simp only [key,ite_eq_right h,ite_eq_right (mt hy.mp h)]

theorem invariant (h : ConnectedComponents.mk x = ConnectedComponents.mk y) : key x = key y :=
  constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent

theorem access {f : Coeff} {m : Plane} {b : Profile} {n l : ℕ∞} (hn : 1 < n)
    (hc : clean (f,m))
    (hw : ∃ᶠ w : Spot in 𝓝 (f,m), ∃ y : sourceFields s Q,
      y.val = center w.1 w.2 ∧ 0 < tr w.1 w.2 ∧ Hopf.row y = (b,n,l)) :
    ∃ x : sourceFields s Q, Hopf.row x = (b,n,l) ∧ key x = code (f,m) := by
  obtain ⟨⟨g,p⟩,⟨x,hx,ht,hr⟩,hu⟩ := (hw.and_eventually hc.near).exists
  have h' : (field x).cycles.encard = n := congrArg (fun a => a.2.1) hr
  have hk : multi x := by rwa [multi,h']
  exact ⟨x,hr,by rw [key,ite_eq_left hk,hx,code_center ht,hu]⟩

end Chambers.Signs
