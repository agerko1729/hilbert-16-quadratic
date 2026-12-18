import ShoalPeak261

/-! Physical displacement near a strong contact in the split well. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open FourCycles Confinement One.Stable Restoration Ascend.Motion
open ChamberSourceVariation (ray)
variable {a : Site→Plane} {v : Site} {x : ℝ}

namespace Peak
variable (h : Peak v a)
include h
theorem at_ray (hx : HasRay (decode v).field (a v) x) : AnalyticAt ℝ (D a) (x,v) ∧
    ∀ᶠ u in 𝓝 (x,v),HasRay (decode u.2).field (a u.2) u.1 :=
  Ascend.regular_ray (Jump.smooth h.q) h.smooth hx h.eval
theorem at_hit (hx : Hit a v x) : AnalyticAt ℝ (D a) (x,v):=(h.at_ray hx.ray).1
theorem good (hx : Hit a v x) : a v∈(decode v).field.good :=
  enclosed_good hx.surrounds h.eval
theorem at_slope (hx : Hit a v x) : AnalyticAt ℝ (dr a) (x,v):=by
  have hd:=(h.at_hit hx).fderiv
  exact (hd.contDiffAt.clm_apply contDiffAt_const).analyticAt
theorem branch_reg : AnalyticAt ℝ (a ∘ g v) 0 := by
  have hh : AnalyticAt ℝ a (g v 0):=by rw [g₀];exact h.smooth
  exact hh.comp (g_smooth v).contDiffAt.analyticAt
theorem ray_neutral (u : Unit a v x) : Restoration.slice (ray (decode v) (a ∘ g v)) 0 x=0 ∧
    deriv (Restoration.slice (ray (decode v) (a ∘ g v)) 0) x=0 :=by
  rw [←view_eq,slice_eq,←dr_eq (h.at_hit u.1).differentiableAt]
  exact ⟨sub_eq_zero.mpr u.1.fix,u.2⟩
theorem need (ha : 0<(decode v).α) (hf : Fixed v) (u : Unit a v x) : Sct.deep (decode v):=by
  obtain ⟨G,_,hr⟩:=u.1.ray.orbit h.eval u.1.fix
  have he:=h.surrounds _ hr.periodic
  have hn:=Ascend.strong_orbit hr.periodic h.eval (horiz _) (h.tr_neg ha).ne he
  have ht:=u.2
  rw [dr_eq (h.at_hit u.1).differentiableAt,delta_eq u.1.ray h.eval,sub_eq_zero] at ht
  exact ChamberInputs.indefinite_sink h.well.mode (fun _ _ _=>hf.2)
    ⟨h.good u.1,h.tr_neg ha⟩ h.height hn hr ht.le

theorem bias (ha : 0<(decode v).α) (hf : Fixed v) (u : Unit a v x) : 0<col (D a) B (x,v):=by
  have hp:=(h.need ha hf u).1
  have hu:=h.at_hit u.1
  have hs : Ascend.SinkMode (decode v):=.inl hp
  have h₀ : (a ∘ g v) 0=a v:=by simp
  obtain ⟨hm,ht⟩:=hs.derivatives h.branch_reg (by rw [h₀];exact h.height)
    (by rw [h₀];exact ⟨h.good u.1,h.tr_neg ha⟩) (by rw [h₀];exact u.1.ray) (h.ray_neutral u).1 (h.ray_neutral u).2
  rw [←view_eq,(cols hu.differentiableAt).2] at hm
  exact hm

variable {ι : Type*} {l : Ultrafilter ι} {b : ι→Site} {e : ι→ℝ}
theorem compact_or_weak (hc : ¬circuit (F v)) (hb : Tendsto b l (𝓝 v)) (he : ∀ᶠ i in (l:Filter ι),Hit a (b i) (e i)) :
    ∃ r,Tendsto e l (𝓝 r) ∧ ((r=0 ∧ (decode v).α=0) ∨ Hit a v r):=by
  let p:=decode v
  let m:=a v
  have ha:=h.smooth.continuousAt.tendsto.comp hb
  have hp : ∀ᶠ i in (l:Filter ι),∃ G,(field (F (b i))).PeriodicOrbit G ∧ launch (a (b i)) (e i)∈G ∧ Lift.up '' G⊆roof :=
    he.mono fun _ hi=>⟨_,hi.periodic,hi.launch_mem,Bautin.Sky.upper_lift hi.upper⟩
  obtain ⟨x,hx,hk⟩:=Limit.local_periodic closed_roof ((works h.q).tendsto.comp hb)
    (h.well.upper_roof) (fun ⟨N,_⟩=>hc (network N)) hp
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
theorem compact (ha : 0<(decode v).α) (hc : ¬circuit (F v)) (hb : Tendsto b l (𝓝 v))
    (he : ∀ᶠ i in (l:Filter ι),Hit a (b i) (e i)) :
    ∃ r,Tendsto e l (𝓝 r) ∧ Hit a v r:=by
  obtain ⟨r,hr,hk⟩:=h.compact_or_weak hc hb he
  exact ⟨r,hr,hk.resolve_left (fun ⟨_,e⟩=>ha.ne' e)⟩
end Peak

end Chambers.Sct.Jump.Shoal
