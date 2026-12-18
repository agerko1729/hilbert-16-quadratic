import StrandCatch261

/-! A periodic orbit of maximal launch radius dominates the
    height of every other periodic orbit surrounding the same mark. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
open Confinement
variable {a:Site→Plane} {G:Set Plane} {x y:Plane} {r:ℝ}

theorem holds (h:Down a v r) (hy:y∈range h.1.L.z):
    Limit.AffineLocal.Stays (F v) roof y:=by
  obtain ⟨u,hd⟩:=h
  change deriv (Confinement.delta _ _) _≤0 at hd
  rw [delta_eq u.ray u.zero,sub_nonpos] at hd
  obtain ⟨G,hG,hr⟩:=u.ray.orbit u.zero u.fix
  have he : launch (a v) r∈G∩markRay (a v) := hG.symm ▸ mem_singleton _
  have hf:=hr.periodic.eq_of_mem u.periodic he.1 u.launch_mem
  have hh : Lift.up '' G⊆roof :=by rw [hf];exact Bautin.Sky.upper_lift u.upper
  have hm:y∈G:=by rw [hf];exact hy
  obtain ⟨z,T,hz,hK⟩ := Lift.of_periodic (f:=F v) hr.periodic
  obtain ⟨t,ht⟩ := hK.symm.subset (mem_image_of_mem Lift.up hm)
  refine ⟨_,_,hz.shift t,by simpa using ht,fun s=>hh (hK.subset (mem_range_self (s+t))),?_⟩
  have heq:range (affine ∘ fun s=>z (s+t))=G:=by
    rw [←Wheel.lift_eq hK]
    ext p
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self (s+t)
    rintro ⟨s,rfl⟩;exact ⟨s-t,by simp⟩
  rw [←Chambers.Return.multiplier (hz.shift t) (heq.symm ▸ hr)]
  exact hd

theorem dominates (ho:Outer a v r) (hg:(decode v).field.PeriodicOrbit G) (hx:x∈G):
    ∃ z∈range ho.hit.L.z,x.2=z.2:=by
  obtain ⟨u,hu,hn,⟨T,hT,hper⟩,he⟩:=ho.hit.periodic
  let L:Loop (decode v).field:=⟨u,hu,hn,T,hT,hper⟩
  have h₀:range L.z=range ho.hit.L.z:=he
  have h₁:=ho.hit.launch_mem
  have hs:=ho.frame.sink.1.surrounds _ ho.hit.periodic
  rw [←h₀] at h₁ hs
  have ht:=horiz (decode v)
  have hz:=ho.frame.zero
  obtain ⟨k⟩:=NestAnnulus.radius L ht hz hs
  have hk:k.r=r:=NestAnnulus.unique_hit L ht hz hs k.pos ho.hit.ray.pos k.hit h₁
  have ha:=ho.frame.sink.1.surrounds _ hg
  have hper' := hg
  obtain ⟨u,hu,hn,⟨T,hT,hper⟩,rfl⟩:=hg
  let M:Loop (decode v).field:=⟨u,hu,hn,T,hT,hper⟩
  obtain ⟨j⟩:=NestAnnulus.radius M ht hz ha
  have hj:Hit a v j.r:=⟨hz,ho.frame.pos,disk_return hper' ha hz ht j.pos j.hit _ ⟨j.pos,le_rfl⟩,
    periodic_fixed hper' ha hz ht j.pos j.hit⟩
  have hh:launch (a v) j.r∈Perko.Chart.frame.chords L:=(k.interval _ j.pos.le).mpr ((ho.last _ hj).trans_eq hk.symm)
  obtain ⟨s,hj⟩:=j.hit
  obtain ⟨t,rfl⟩:=hx
  change u s=launch (a v) j.r at hj
  have hf:u s∈Perko.Chart.frame.chords L:=hj.symm ▸ hh
  have hy:u t∈Perko.Chart.frame.chords L:=by
    rcases le_total s t with h|h
    · exact (Perko.Chart.frame.arc_chords_iff ht L (fun t _=>hu t) (right_mem_Icc.mpr h)).mpr hf
    exact (Perko.Chart.frame.arc_chords_iff ht L (fun t _=>hu t) (right_mem_Icc.mpr h)).mp hf
  obtain ⟨s,t,h₁,_,_,_⟩:=hy
  refine ⟨L.z s,h₀ ▸ mem_range_self _,?_⟩
  simpa only [Perko.Chart.height] using h₁.symm
end Chambers.Sct.Jump.Wire
