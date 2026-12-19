import InletThree261
import ShoalRow261
import LastTypes261

/-! At most four three-direction chambers with two
    equilibria of each determinant sign and a double nest. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
open Jump.Shoal (Four Two Front Doubles SourceSide)
variable {r s:Row}
theorem four_of {n:ℕ} (h:r∈Last.sector n 2 2):Four r:=by
  have he:=(Zeros.profile_index r.2.1).2
  have ht:Last.pos r=2:=h.1
  have hs:Last.sad r=2:=h.2.1
  unfold Last.pos at ht
  unfold Last.sad at hs
  exact ⟨Ascend.source_three r.2.2.1,by omega,hs⟩
theorem two_reflect (h:Two f):Two (reflect f):=by
  have hx:=congrArg Prod.fst (congrArg Prod.snd (SecWeak.profile_flip f))
  exact hx.trans h
theorem marked_reflect (x:Row):vel (reflect x.val) 0=0 ∧ 0<tr (reflect x.val) 0 ∧
    tr (reflect x.val) 0^2<4*det (reflect x.val) 0:=by
  rw [←flipY_zero,reflect_tr,reflect_det]
  refine ⟨?_,zero_lt_one.trans_eq x.2.2.2.1.2.symm,(occupied_focus x.2.2.2.2.2.1).2⟩
  rw [vel,reflect_hom,←vel,x.2.2.2.1.1,flipY_zero]
def chosen (A:Coeff→Prop):Set Row:={x|A (reflect x.val)}
theorem front_cover:Front⊆chosen Sheet.Origin ∪ (chosen Sheet.Bay ∪ chosen Sheet.Ridge):=by
  intro r hr
  obtain ⟨h,h₁,h₂⟩:=marked_reflect r
  have hg:(sizes (reflect r.val) 0).2=2:=by rw [←flipY_zero,←sizes_reflect,hr.1.2]
  exact three hr.2 ((reflect_U _).mpr r.2.1) (two_reflect hr.1.1.2.2) h h₁ h₂ hg
theorem count_chosen {A:Coeff→Prop} (h:∀ f g,A f → A g → JoinedIn U f g):
    (ConnectedComponents.mk '' chosen A).encard≤1:=by
  rw [encard_le_one_iff_subsingleton]
  rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
  apply row_component
  have he:=h _ _ hr hs
  have hj:JoinedIn U (reflect (reflect r.val)) (reflect (reflect s.val)):=
    (he.map reflect_cont.continuousOn).mono (by rintro _ ⟨x,hx,rfl⟩;exact (reflect_U _).mpr hx)
  simpa only [reflect_twice] using hj
theorem front_count:(ConnectedComponents.mk '' Front).encard≤3:=by
  have h:=count_chosen (A:=Sheet.Origin) (fun _ _ h k=>h.join k)
  have k:=count_chosen (A:=Sheet.Bay) (fun _ _ h k=>h.join k)
  have j:=count_chosen (A:=Sheet.Ridge) (fun _ _ h k=>h.join k)
  apply (encard_mono (image_mono front_cover)).trans
  rw [image_union,image_union,show (3:ℕ∞)=1+(1+1) by norm_num]
  exact (encard_union_le ..).trans (add_le_add h ((encard_union_le ..).trans (add_le_add k j)))
theorem doubles_count:Last.tally 2 2 2≤4:=by
  have h:Last.sector 2 2 2⊆Doubles:=fun _ h=>⟨four_of h,congrArg Prod.snd h.2.2⟩
  apply (encard_mono (image_mono h)).trans
  exact Jump.Shoal.bound_front.trans ((add_le_add front_count le_rfl).trans_eq (by norm_num))
end Chambers.Sct.Inlet
