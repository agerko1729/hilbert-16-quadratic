import QuayKnots261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Limit
open Trident (Sound)
variable {S:Set Space}
def Includes (S:Set Space) (u:Patch):=∀ (m:Plane) (x:ℝ) (h:Cross (Basin.form u) m x),
    Lift.up '' range h.L.z⊆S
theorem covers (h:Sound p m) (hr:0<r):∀ᶠ v in 𝓝 (code p),Includes (band p r) v:=by
  obtain ⟨K,B,hK,_,hP⟩:=Trident.pack h.toArea h.dn
  have hu:∀ᶠ v in 𝓝 (code p),∀ y∈K,Trident.Y (Basin.form v) y<Trident.Y p y+r:=by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    have hc:ContinuousAt (fun z:Patch×Plane=>Trident.Y p z.2+r) (code p,y):=by unfold Trident.Y;fun_prop
    exact (Trident.cont_data h.toArea h.dn y).2.2.eventually_lt hc (lt_add_of_pos_right _ hr)
  filter_upwards [hu,hP] with v hv hh m x k w hw
  obtain ⟨z,hz,rfl⟩:=hw
  have hp:=hh m k.L (enclosed_good k.surrounds k.zero) k.pos k.surrounds
      (fun t=>k.upper (mem_range_self t)) z hz
  rw [fits (Wheel.up_pos z),Lift.affine_up]
  exact ⟨(k.upper hz).le,by linarith only [hp.2.1,hv z hp.1]⟩

def Down (p:Params) (m:Plane) (x:ℝ):=Cross p m x ∧ deriv (δ p m) x≤0
theorem Down.stays (h:Down (Basin.form v) m x) (hi:Includes S v):
    Limit.AffineLocal.Stays (model (Basin.form v)) S (launch m x):=by
  obtain ⟨u,hd⟩:=h
  change deriv (Confinement.delta _ _) _≤0 at hd
  rw [delta_eq u.ray u.zero,sub_nonpos] at hd
  obtain ⟨G,hG,hr⟩:=u.ray.orbit u.zero u.fix
  have he:launch m x∈G∩markRay m:=hG.symm ▸ mem_singleton _
  have hh:Lift.up '' G⊆S:=by
    rw [hr.periodic.eq_of_mem u.periodic he.1 u.launch_mem]
    exact hi _ _ u
  obtain ⟨z,T,hz,hK⟩ := Lift.of_periodic (f:=model (Basin.form v)) hr.periodic
  obtain ⟨t,ht⟩ := hK.symm.subset (mem_image_of_mem Lift.up he.1)
  refine ⟨_,_,hz.shift t,by simpa using ht,fun s=>hh (hK.subset (mem_range_self (s+t))),?_⟩
  have heq:range (affine ∘ fun s=>z (s+t))=G:=by
    rw [←Wheel.lift_eq hK]
    ext p
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self (s+t)
    rintro ⟨s,rfl⟩;exact ⟨s-t,by simp⟩
  rw [←Chambers.Return.multiplier (hz.shift t) (heq.symm ▸ hr)]
  exact hd

end Chambers.Quay
