import SctJumpHeld261
import SctJumpGate261

/-! Nonexpanding periodic rays cannot approach
    a circuit through a saddle of positive trace.
    No hypothesis of global hyperbolicity is needed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement One.Stable
variable {v : Site} {a : Site→Plane} {x : ℝ}
theorem Well.expands (h : Well (decode v)) : Limit.AffineLocal.Expands (F v) roof:=by
  refine ⟨by rw [tag h.mode];norm_num,?_⟩
  intro z hS hz hw
  have he := finite_zero hw.ne' hz.2.1
  have hd := (hz.2.2.resolve_right (fun hh=>hw.ne' hh.1)).2
  have hh : 0<tr (F v) (affine z) := by
    obtain ⟨m,_,_,_,hd',_,_,ht,_⟩:=limiting_mark _ h.bound
    have hn:affine z≠m:=by
      intro e
      rw [e] at hd
      exact (hd'.trans_eq (Ascend.determinant ..)).not_gt hd
    exact (ht _ (div_nonneg hS hw.le) hn ((Ascend.evalu ..).trans he.2)).trans_eq (Ascend.trace ..)
  have hv : radial (F v) z=0 := by
    have hx := congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Chambers.Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero]
  exact mul_pos hw hh

def Down (a : Site→Plane) (v : Site) (x:ℝ):=Hit a v x ∧ deriv (scalar a v) x≤0
theorem Outer.downward (h:Outer a v x):Down a v x:=
  ⟨h.hit,(dr_eq (h.frame.at_hit h.hit).differentiableAt).symm.trans_le h.down.le⟩
theorem Down.stays (h : Down a v x) : Limit.AffineLocal.Stays (F v) roof (launch (a v) x):=by
  obtain ⟨u,hd⟩:=h
  change deriv (Confinement.delta _ _) _≤0 at hd
  rw [delta_eq u.ray u.zero,sub_nonpos] at hd
  obtain ⟨G,hG,hr⟩:=u.ray.orbit u.zero u.fix
  have he : launch (a v) x∈G∩markRay (a v) := hG.symm ▸ mem_singleton _
  have hh : Lift.up '' G⊆roof :=by
    rw [hr.periodic.eq_of_mem u.periodic he.1 u.launch_mem]
    exact Bautin.Sky.upper_lift u.upper
  obtain ⟨z,T,hz,hK⟩ := Lift.of_periodic (f:=F v) hr.periodic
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

namespace Peak
variable (h : Peak v a)
include h
variable {ι : Type*} {l : Ultrafilter ι} {b : ι→Site} {e : ι→ℝ}
theorem down_limit (hb : Tendsto b l (𝓝 v)) (he' : ∀ᶠ i in (l:Filter ι),Down a (b i) (e i)) :
    ∃ r,Tendsto e l (𝓝 r) ∧ ((r=0 ∧ (decode v).α=0) ∨ Hit a v r):=by
  let p:=decode v
  let m:=a v
  have ha:=h.smooth.continuousAt.tendsto.comp hb
  have he:=he'.mono fun _ hi=>hi.1
  obtain ⟨x,hx,hk⟩:=Limit.AffineLocal.held closed_roof ((works h.q).tendsto.comp hb)
    (Limit.well_upper h.well) (Limit.neg_well_upper h.well) (infinite_good h.well.mode) h.well.expands
    (he'.mono fun _ hi=>hi.stays)
  let r:=x.1-m.1
  have hr : Tendsto e l (𝓝 r):=by simpa [launch,r,m] using hx.fst_nhds.sub ha.fst_nhds
  have hpos:=ge_of_tendsto hr (he.mono fun _ hi=>hi.ray.pos.le)
  have hy : x.2=m.2:=tendsto_nhds_unique (by simpa [launch] using hx.snd_nhds) ha.snd_nhds
  have eq : launch m r=x:=by ext <;>simp [launch,r,hy]
  rcases hk with ⟨hk,ht⟩|⟨G,hG,hxG⟩
  · have hu:=Params.nullcline_of_mark (p:=p) (hy.symm ▸ h.height) ((Ascend.evalu _ _).trans hk)
    have hv:=Params.nullcline_of_mark h.height h.eval
    have heq : x=m:=hu.trans (by rw [hy];exact hv.symm)
    rw [heq] at ht
    exact ⟨r,hr,.inl ⟨by simp [r,heq],h.trace_eq.mp ((Ascend.trace ..).trans ht)⟩⟩
  have hz:=h.surrounds _ hG
  change p.field.PeriodicOrbit G at hG
  have hr' : 0<r:=by
    rcases hpos.eq_or_lt with hh|hh
    swap;exact hh
    rw [←hh] at eq
    have eq' : x=m:=by simpa [launch,show ((0,0):Plane)=0 from rfl] using eq.symm
    obtain ⟨z,hd,hu,⟨T,hT,hper⟩,rfl⟩ := hG
    obtain ⟨t,hv⟩ := hxG
    have hk := (show Loop p.field from ⟨z,hd,hu,T,hT,hper⟩).regular t
    exact (hk (by change p.field.eval (z t)=0;rw [hv,eq'];exact h.eval)).elim
  refine ⟨r,hr,.inr ?_⟩
  exact ⟨h.eval,h.height,disk_return hG hz h.eval (horiz p) hr' (eq.symm ▸ hxG) r ⟨hr',le_rfl⟩,
    periodic_fixed hG hz h.eval (horiz p) hr' (eq.symm ▸ hxG)⟩
end Peak
end Chambers.Sct.Jump
