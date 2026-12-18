import SctJump261
import AscendTight261

/-! All neutral radii of fields approaching a
    strong contact without a loop approach neutral
    radii of the limiting field. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement One.Stable
variable {a : Site→Plane} {v : Site} {x : ℝ}
abbrev Hit (a : Site→Plane) (v : Site) (x : ℝ):=Cross (decode v) (a v) x
def D (a : Site→Plane) (u : ℝ × Site):=Confinement.delta (decode u.2).field (a u.2) u.1
def dr (a : Site→Plane) (u : ℝ × Site):=fderiv ℝ (D a) u (1,0)
def Unit (a : Site→Plane) (v : Site) (x : ℝ):=Hit a v x ∧ dr a (x,v)=0
theorem dr_eq (hu : DifferentiableAt ℝ (D a) (x,v)) :
    dr a (x,v)=deriv (Confinement.delta (decode v).field (a v)) x:=
  (hu.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x v))).deriv.symm

namespace Frame
variable (h : Frame v a)
include h
theorem at_ray (hx : HasRay (decode v).field (a v) x) : AnalyticAt ℝ (D a) (x,v) ∧
    ∀ᶠ u in 𝓝 (x,v),HasRay (decode u.2).field (a u.2) u.1 :=
  Ascend.regular_ray (Jump.smooth h.q) h.smooth hx h.zero
theorem at_hit (hx : Hit a v x) : AnalyticAt ℝ (D a) (x,v):=(h.at_ray hx.ray).1
theorem good (hx : Hit a v x) : a v∈(decode v).field.good :=
  enclosed_good hx.surrounds h.zero
theorem at_slope (hx : Hit a v x) : AnalyticAt ℝ (dr a) (x,v):=by
  have hd:=(h.at_hit hx).fderiv
  exact (hd.contDiffAt.clm_apply contDiffAt_const).analyticAt
theorem regular (hn : ∀ x,¬Unit a v x) : F v∈U:=by
  apply (regular_iff _).mpr
  rintro (he|he|he|he)
  · exact h.sink.regular he
  · exact infinite_good h.range he
  swap;exact h.safe he
  apply Capture.nonneutral_of_hyperbolic _ he
  intro G hp
  have hs:=h.sink.1.surrounds G hp
  change (decode v).field.PeriodicOrbit G at hp
  obtain ⟨u,_,hu,he⟩ := launches hp hs
  have hr:=disk_return hp hs h.zero (horiz _) hu (he true) _ ⟨hu,le_rfl⟩
  have hv:=periodic_fixed hp hs h.zero (horiz _) hu (he true)
  have hx : Hit a v (u true):=⟨h.zero,h.pos,hr,hv⟩
  have hne : dr a (u true,v)≠0:= fun hg=>hn _ ⟨hx,hg⟩
  rw [dr_eq (h.at_hit hx).differentiableAt,delta_eq hr h.zero,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩ := hr.orbit h.zero hv
  have hmem : launch (a v) (u true)∈Γ∩markRay (a v) := hΓ.symm ▸ mem_singleton _
  rw [hp.eq_of_mem hP.periodic (he true) hmem.1]
  exact ⟨_,_,hP,hne⟩
theorem danger (he : F v∉U) : ∃ x,Unit a v x:=by
  by_contra! hn
  exact he (h.regular hn)
theorem tangent (hx : Unit a v x) : neutral (F v):=by
  obtain ⟨hz,he⟩:=hx
  rw [dr_eq (h.at_hit hz).differentiableAt,delta_eq hz.ray h.zero,sub_eq_zero] at he
  obtain ⟨G,_,hr⟩:=hz.ray.orbit h.zero hz.fix
  exact (Chambers.Return.neutral_iff_return _).mpr ⟨_,_,_,hr,he⟩

variable {ι : Type*} {l : Ultrafilter ι} {b : ι→Site} {e : ι→ℝ}
theorem compact (hb : Tendsto b l (𝓝 v)) (he : ∀ᶠ i in (l:Filter ι),Hit a (b i) (e i)) :
    ∃ r,Tendsto e l (𝓝 r) ∧ Hit a v r:=by
  let p:=decode v
  let m:=a v
  have ha:=h.smooth.continuousAt.tendsto.comp hb
  have hp : ∀ᶠ i in (l:Filter ι),∃ G,(field (F (b i))).PeriodicOrbit G ∧ launch (a (b i)) (e i)∈G :=
    he.mono fun _ hi=>⟨_,hi.periodic,hi.launch_mem⟩
  obtain ⟨x,hx,hk⟩:=Limit.periodic_point ((works h.q).tendsto.comp hb)
    h.sink.1.simple (infinite_good h.range) h.safe hp
  let r:=x.1-m.1
  have hr : Tendsto e l (𝓝 r):=by simpa [launch,r,m] using hx.fst_nhds.sub ha.fst_nhds
  have hpos:=ge_of_tendsto hr (he.mono fun _ hi=>hi.ray.pos.le)
  have hy : x.2=m.2:=tendsto_nhds_unique (by simpa [launch] using hx.snd_nhds) ha.snd_nhds
  have eq : launch m r=x:=by ext <;>simp [launch,r,hy]
  rcases hk with ⟨hk,ht⟩|⟨G,hG,hxG⟩
  · have hu:=Params.nullcline_of_mark (p:=p) (hy.symm ▸ h.pos) ((Ascend.evalu _ _).trans hk)
    have hv:=Params.nullcline_of_mark h.pos h.zero
    have heq : x=m:=hu.trans (by rw [hy];exact hv.symm)
    rw [heq] at ht
    exact (h.sink.2.ne ht).elim
  have hz:=h.sink.1.surrounds _ hG
  change p.field.PeriodicOrbit G at hG
  have hr' : 0<r:=by
    rcases hpos.eq_or_lt with hh|hh
    swap;exact hh
    rw [←hh] at eq
    have eq' : x=m:=by simpa [launch,show ((0,0):Plane)=0 from rfl] using eq.symm
    obtain ⟨z,hd,hu,⟨T,hT,hper⟩,rfl⟩ := hG
    obtain ⟨t,hv⟩ := hxG
    have hk := (show Loop p.field from ⟨z,hd,hu,T,hT,hper⟩).regular t
    exact (hk (by change p.field.eval (z t)=0;rw [hv,eq'];exact h.zero)).elim
  exact ⟨r,hr,h.zero,h.pos,disk_return hG hz h.zero (horiz p) hr' (eq.symm ▸ hxG) r ⟨hr',le_rfl⟩,
    periodic_fixed hG hz h.zero (horiz p) hr' (eq.symm ▸ hxG)⟩
theorem compact_unit (hb : Tendsto b l (𝓝 v)) (he : ∀ᶠ i in (l:Filter ι),Unit a (b i) (e i)) :
    ∃ r,Tendsto e l (𝓝 r) ∧ Unit a v r:=by
  obtain ⟨r,hr,hx⟩:=h.compact hb (he.mono fun _ hu=>hu.1)
  exact ⟨r,hr,hx,tendsto_nhds_unique ((h.at_slope hx).continuousAt.tendsto.comp (hr.prodMk_nhds hb))
    (tendsto_const_nhds.congr' (he.mono fun _ hu=>hu.2.symm))⟩
end Frame
end Chambers.Sct.Jump
