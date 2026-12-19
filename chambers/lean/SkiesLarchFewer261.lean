import SkiesLarchSap261
import SkiesLarchTrail261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Trine Coast
open Dune.Arch (Falling)
variable {w:Data}
theorem powered (h:v.Placed p w) (ht:¬neutral w.f):¬neutral (model p):=by
  obtain ⟨M,u,s,hs,he,_⟩:=passage h
  intro hh
  have hp:=Bautin.neutral_scale (inv_ne_zero hs.ne) (he.inverse.orbital.carry_neutral hh)
  exact ht (by simpa [smul_smul,hs.ne] using hp)
open FourCycles.Confinement (delta_eq disk_return horiz)
theorem unit_free (he:¬neutral (model p)) (h:Cross p (vertex p) x):deriv (δ p.field (vertex p)) x≠0:=by
  intro hn
  rw [delta_eq h.ray h.zero] at hn
  obtain ⟨G,_,hr⟩:=h.ray.orbit h.zero h.fix
  apply he
  rw [Return.neutral_iff_return,model_field]
  exact ⟨_,_,_,hr,sub_eq_zero.mp hn⟩
theorem marked {m:Plane} (he:¬neutral (model p)) (h:Cross p m x):
    ∃G∈p.field.nest m,G∩FourCycles.markRay m={FourCycles.launch m x}:=by
  obtain ⟨G,hG,hr⟩:=h.ray.orbit h.zero h.fix
  have hh:=show FourCycles.launch m x∈G∩FourCycles.markRay m from hG.symm ▸ mem_singleton _
  have hi:FourCycles.Surrounds G m:=by rw [hr.periodic.eq_of_mem h.periodic hh.1 h.launch_mem];exact h.surrounds
  have hp:=hr.periodic
  rw [←model_field] at hp
  have hz:=Return.orbit_isolated he hp
  rw [model_field] at hz
  exact ⟨G,⟨hz,h.zero,hi⟩,hG⟩
theorem same_pair (he:¬neutral (model p)) (hn:(p.field.nest (vertex p)).encard≤1)
    (hx:Cross p (vertex p) x) (hy:Cross p (vertex p) y):x=y:=by
  obtain ⟨G,hG,hg⟩:=marked he hx
  obtain ⟨K,hK,hk⟩:=marked he hy
  rw [encard_le_one_iff_subsingleton.mp hn hG hK,hk] at hg
  have hu:=congrArg Prod.fst (singleton_injective hg.symm)
  simp only [FourCycles.launch] at hu
  simpa using hu
theorem Grove.of_few (h:Grove v p) (hw:v.Placed p w) (hf:Few w.f w.q) (hc:¬circuit w.f):Sap v p:=by
  obtain ⟨x,hx⟩:=edge hw (encard_ne_zero.mp (hf.2.trans_ne one_ne_zero))
  refine ⟨h,?_,⟨x,hx⟩,hw.eq ▸ hc⟩
  have hm:=powered hw hf.1
  have hn: (p.field.nest (vertex p)).encard≤1:=(newCount hw).symm.le.trans hf.2.le
  have hr:=h.tree
  have hp:0<Hopf.first (model p) (vertex p):=by
    apply pos_of_mul_pos_right _ (pow_pos hr.freq_pos 3).le
    rw [hr.first,←hr.grade];exact mul_pos hr.pos h.rise
  obtain ⟨L,hL,ht⟩:=Basin.positive_test ((evalu ..).symm.trans hr.zero) ((Ascend.trace ..).symm.trans hr.weak)
    (by rw [←field_det,model_field];exact hr.positive) hp hx.ray.pos
  have hu(t)(hs:t∈Icc L x):=disk_return hx.periodic hx.surrounds hx.zero (FourCycles.Confinement.horiz p) hx.ray.pos hx.launch_mem _ ⟨hL.1.trans_le hs.1,hs.2⟩
  obtain ⟨r,hy,he,hd⟩:=FourCycles.One.Stable.find_cross false (f:=δ p.field (vertex p)) hL.2
    (fun r hr=>((hu r hr).regular hx.zero).1.sub analyticAt_id) ⟨ht.le,(sub_eq_zero.mpr hx.fix).le⟩
  have hv:Cross p (vertex p) r:=⟨hx.zero,hx.pos,hu r hy,sub_eq_zero.mp he⟩
  intro t ht
  rw [same_pair hm hn ht hv]
  exact hd.lt_of_ne (unit_free hm hv)
end Chambers.Skies.Median.Haven.Larch