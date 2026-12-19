import SurgeCamp261
import SurgeStrip261
import InletReverse261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
def sky:Set Space:={z|0≤z.1.2}
theorem sky_closed:IsClosed sky:=isClosed_le continuous_const continuous_fst.snd
theorem area_sky (h:Area q C r):Limit.AffineLocal.Expands (-F q C r) sky:=by
  refine ⟨by rw [Sct.Inlet.neg_tag,h.kind];norm_num,?_⟩
  intro z hm hz hw
  have he:=finite_zero hw.ne' hz.2.1
  have hd:=(hz.2.2.resolve_right (fun hh=>hw.ne' hh.1)).2
  have hv:radial (-F q C r) z=0:=by
    have hx:=congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero,Node.neg_tr]
  rw [Node.neg_vel,neg_eq_zero] at he
  rw [Node.neg_det] at hd
  exact mul_pos hw (neg_pos.mpr (h.cooling he.2 hd (div_nonneg hm hw.le)))
theorem sky_orbit (hp:p.field.PeriodicOrbit G) (hs:Surrounds G m) (he:p.field.eval m=0) (ha:0<m.2):Lift.up '' G⊆sky:=by
  rintro z ⟨u,hu,rfl⟩
  have hh:=rotation_aligned hp hs he Perko.Chart.frame (horizon p) hu
  have ht:0<m.2*u.2:=by
    simpa [DoubleParams.field,DoubleParams.chart,Perko.Chart.field,Poly.dx,FourCycles.Field.rotation,
      Poly.tangent,Perko.Chart.frame] using hh
  have hv:=pos_of_mul_pos_right ht ha.le
  change 0≤(Lift.speed u)⁻¹*u.2
  exact (mul_pos (inv_pos.mpr (Lift.speed_pos u)) hv).le
structure Red (q C:ℝ) (r:Slice) (m:Plane) (x:ℝ) (G:Set Plane):Prop where
  hit:x∈hits (field (F q C r)) m
  up:0≤deriv (Confinement.delta (field (F q C r)) m) x
  orbit:(field (F q C r)).PeriodicOrbit G
  peg:launch m x∈G
theorem Carries.red (c:Carries f q C r m):∃x G,Red q C r m x G:=by
  have hm:=Loaded_good c.loaded
  obtain ⟨x,hx,hh⟩:=changes hm (horizon (chart q C r)) ((field_trace ..).trans_ne c.loaded.trace)
    (congrArg Prod.snd c.loaded.full) true
  obtain ⟨G,hG,hr⟩:=hx.1.orbit hm.1 (sub_eq_zero.mp hx.2)
  exact ⟨x,G,hx,hh,hr.periodic,(hG.symm.subset (mem_singleton _)).1⟩
theorem Red.stay (h:Red q C r m x G) (c:Carries f q C r m) {z:Plane} (hz:z∈G):
    Limit.AffineLocal.Stays (-F q C r) sky z:=by
  have hm:=Loaded_good c.loaded
  have hh:=sky_orbit (p:=chart q C r) h.orbit ((scene c.area.small hm).surround h.orbit) hm.1 c.loaded.pos
  have hd:=h.up
  rw [delta_eq h.hit.1 hm.1,sub_nonneg] at hd
  obtain ⟨I,hi,hr⟩:=h.hit.1.orbit hm.1 (sub_eq_zero.mp h.hit.2)
  have he:=hr.periodic.eq_of_mem h.orbit (hi.symm.subset (mem_singleton _)).1 h.peg
  subst I
  obtain ⟨w,T,hw,hK⟩:=Lift.of_periodic h.orbit
  obtain ⟨t,ht⟩:=hK.symm.subset (mem_image_of_mem Lift.up hz)
  apply Sct.Inlet.reverse_bound (hw.shift t) (by simpa using ht) (fun s=>hh (hK.subset (mem_range_self (s+t))))
  have heq:range (affine ∘ fun s=>w (s+t))=G:=by
    rw [←Wheel.lift_eq hK]
    ext p
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self (s+t)
    rintro ⟨s,rfl⟩;exact ⟨s-t,by simp⟩
  rw [←Chambers.Return.multiplier (hw.shift t) (heq.symm ▸ hr)]
  exact hd
end Chambers.Rock.Surge