import CrowdEndpoint261
import CrowdRow261
/-! Reduction of the mixed single-orbit row to weak continuations. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {x y : SecWeak.Row} {f : Coeff}

def Arrived (f : Coeff) := ∃g a b s, Endpoint g a b s ∧ Hopf.approaches f g

theorem arrival (h : profile x=(1,1,2,1)) (hn : (sizes x 0).2=1) :
    Landed (reflect x) ∨ Arrived (reflect x) := by
  let f := reflect x
  have hf : f∈U := (reflect_U _).mpr x.2.1
  have hr : Wheel.Rotor f := SecWeak.rotor_flip x.2.2.2.1.1 x.2.2.2.2.1
  have he : profile f=(1,1,2,1) := (SecWeak.profile_flip x).trans h
  have ht : 0<tr f 0 := by simpa [f,flipY_zero] using ((zero_lt_one.trans_eq x.2.2.2.1.2.symm).trans_eq (reflect_tr x 0).symm)
  have hi := fun h : badInfinity f=>no_event hf (.inr (.inl h))
  obtain ⟨a,b,hd,hk⟩ := Node.has_Q (Node.Elliptic.delta_negative hi (congrArg Prod.fst he))
  have hz : sizes f 0=sizes x 0 := by simpa [flipY_zero] using (sizes_reflect x 0).symm
  obtain ⟨s,hs⟩ := venture_of hf he hd hk hr ht (by rwa [hz])
  have hE : Expedition a b f s := ⟨hs,he⟩
  rcases hE.march (by rw [hz];exact x.2.2.2.2.2.2) with hh|⟨g,v,hg,hj,hr,hu⟩
  · exact .inl hh
  obtain ⟨he,hf⟩ := hg.toVenture.arrival hr hu
  exact .inr ⟨_,_,_,_,he,hf.prepend hj⟩

end Chambers.Fence.Crowd
