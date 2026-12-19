import CoveEnd261
import ShoalSign261

/-! Every four-zero double in the signed sink sector
    belongs to a single chamber of the normalized quotient. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open Chambers.Affine
variable {r s:Row} {g:Coeff}
def Doubles:Set Row:={r | Four r ∧ (sizes r 0).2=2}
def Front:={r∈Doubles | SourceSide r}
def Back:={r∈Doubles | SinkSide r}
theorem cover:Doubles⊆Front ∪ Back:=by
  intro r hr
  rcases hr.1.sides (by rw [hr.2];norm_num) with h|h
  · exact .inl ⟨hr,h⟩
  exact .inr ⟨hr,h⟩
theorem reduce (h:r∈Back):∃ f∈PairModel,JoinedIn U (-r.val) f:=by
  obtain ⟨v,hv,hp,hj⟩:=h.2.reach h.1.1 (by rw [h.1.2];norm_num)
  refine ⟨F v,⟨v,hv,hp,rfl,hj.target_mem,(count hj).symm.trans ?_⟩,hj⟩
  change (sizes (-r.val) 0).1=2
  rw [←sizes_neg,r.2.2.2.2.2.2,h.1.2]
theorem back_compare (h:r∈Back) (k:s∈Back):ConnectedComponents.mk r=ConnectedComponents.mk s:=by
  obtain ⟨f,hf,hj⟩:=reduce h
  obtain ⟨g,hg,hk⟩:=reduce k
  apply row_component
  simpa only [neg_neg] using joined_reverse ((hj.trans (Cove.pairs_join _ hf _ hg)).trans hk.symm)
theorem back_bound:(ConnectedComponents.mk '' Back).encard≤1:=by
  rw [encard_le_one_iff_subsingleton]
  rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
  exact back_compare hr hs
theorem bound_front:(ConnectedComponents.mk '' Doubles).encard≤(ConnectedComponents.mk '' Front).encard+1:=by
  apply (encard_mono (image_mono cover)).trans
  rw [image_union]
  exact (encard_union_le ..).trans (add_le_add le_rfl back_bound)

end Chambers.Sct.Jump.Shoal
