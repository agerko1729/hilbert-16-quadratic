import Expansion261

open Set Function
noncomputable section
namespace Chambers
open Chambers.Affine

/-- The level set in coefficient space for the number of distinct nonconstant
periodic orbit images of the compactified flow. -/
def countLevel (n:ℕ∞):Set Coeff:={f|f∈U∧(sphereOrbits f).encard=n}
/-- Ambient connected components containing a field at level n. -/
def countComponents (n:ℕ∞):Set (ConnectedComponents U):=
  {c|∃f:U,ConnectedComponents.mk f=c∧(sphereOrbits f.val).encard=n}
namespace ByCount
variable {n:ℕ∞}
theorem member (x:U):ConnectedComponents.mk x∈countComponents n↔(sphereOrbits x.val).encard=n:=by
  refine ⟨?_,fun h=>⟨x,rfl,h⟩⟩
  rintro ⟨y,he,hh⟩
  exact (Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp he.symm) mem_connectedComponent).trans hh

def project (f:countLevel n):U:=⟨f.val,f.2.1⟩
theorem continuous_project:Continuous (project (n:=n)):=continuous_subtype_val.subtype_mk _
theorem project_inj {x y:countLevel n}
    (he:ConnectedComponents.mk (project x)=ConnectedComponents.mk (project y)):
    ConnectedComponents.mk x=ConnectedComponents.mk y:=by
  have:LocallyPathConnectedSpace U:=open_U.locallyPathConnectedSpace
  obtain ⟨j⟩:=(joined_iff_component (project x) (project y)).mpr he
  have hi t:(j t).val∈countLevel n:=by
    have hh:=Capture.count_constant.apply_eq_of_isPreconnected (isPreconnected_range j.continuous)
      (mem_range_self t) (mem_range_self 0)
    rw [j.source] at hh
    exact ⟨(j t).property,hh.trans x.2.2⟩
  let k:=fun t=>(⟨(j t).val,hi t⟩:countLevel n)
  have hc:Continuous k:=(continuous_subtype_val.comp j.continuous).subtype_mk hi
  refine mk_eq_of_preconnected (isPreconnected_range hc) ⟨0,?_⟩ ⟨1,?_⟩
  · exact Subtype.ext (congrArg (fun t:U=>t.val) j.source)
  exact Subtype.ext (congrArg (fun t:U=>t.val) j.target)
def embed (c:ConnectedComponents (countLevel n)):countComponents n:=
  ⟨continuous_project.connectedComponentsMap c,by
    obtain ⟨x,rfl⟩:=ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk]
    exact (member _).mpr x.2.2⟩
theorem both:Bijective (embed (n:=n)):=by
  constructor
  · intro c d he
    obtain ⟨x,rfl⟩:=ConnectedComponents.surjective_coe c
    obtain ⟨y,rfl⟩:=ConnectedComponents.surjective_coe d
    apply project_inj
    simpa only [embed,Continuous.connectedComponentsMap_mk] using congrArg Subtype.val he
  rintro ⟨_,f,rfl,hf⟩
  let x:countLevel n:=⟨f.val,f.property,hf⟩
  exact ⟨ConnectedComponents.mk x,Subtype.ext (continuous_project.connectedComponentsMap_mk x)⟩
end ByCount

/-- The bijection is induced by the inclusion of the level into U. -/
def levelEquiv (n:ℕ∞):ConnectedComponents (countLevel n) ≃ countComponents n:=
  Equiv.ofBijective ByCount.embed ByCount.both

end Chambers
