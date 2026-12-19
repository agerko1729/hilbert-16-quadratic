import ZgladeMotion261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune.Glade
open FourCycles Confinement Restoration One.Stable
open Chambers.Affine
open Bautin (model)
open Bautin.Sky (Flight Roof)
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {v:Shelf.Site} {x y r t s:ℝ} {f:Coeff} {m:Plane}

namespace Spring
open Arch.Arc.Loom (touch_closed)
def Goal (f:Coeff):=∃q,Summit q ∧ 5<Focused.strength q ∧ ¬circuit (model q) ∧ Touch 2 true f (codeP q)

theorem Hill.window (h:Hill p):∃T r,∀ᶠs in 𝓝 (0:ℝ),0≤s→Stream p s T r:=by
  obtain ⟨r,hr,hP⟩:=h.toSummit.pool
  have hu:∀ᶠv in 𝓝 (codeP p),Pool v r:=eventually_eventually_nhds.mpr hP
  have hS:Tendsto (fun z:ℝ×ℝ=>codeP (trail p z.1 z.2)) (𝓝 (0,0)) (𝓝 (codeP p)):=by
    simpa only [h.start] using (h.smooth 0 (t:=0) ⟨le_rfl,zero_le_one⟩).tendsto
  obtain ⟨R,hR,hU⟩:=prod_radius (hS.eventually hu)
  obtain ⟨T,hT,hV⟩:=exists_between (lt_min hR zero_lt_one)
  refine ⟨T,r,hU.mono fun s hs h₀=>⟨h,hr,hT,hV.trans_le (min_le_right _ _),h₀,fun t ht=>hs t ?_⟩⟩
  rw [abs_of_nonneg ht.1];exact ht.2.trans_lt (hV.trans_le (min_le_left _ _))

theorem Hill.finish (h:Hill p) (hz:Touch 2 true f (codeP p)):Goal f:=by
  obtain ⟨T,r,hW⟩:=h.window
  let w:=hW.self_of_nhds le_rfl
  have ha:∀ᶠs in 𝓝[>] (0:ℝ),∀t∈Icc 0 T,Reach f (trail p s t):=by
    filter_upwards [eventually_mem_nhdsWithin,hW.filter_mono nhdsWithin_le_nhds,push h.toSummit hz] with s hs hw hp
    exact (hw hs.le).all hs hz hp
  have hC (u:ℝ) (hu:u∈Icc 0 T):Touch 2 true f (codeP (trail p 0 u)):=by
    have hd:ContinuousAt (fun s=>codeP (trail p s u)) 0:=(h.smooth 0 (w.unit hu)).comp (f:=fun s=>(s,u)) (by fun_prop)
    exact (touch_closed 2 true f).mem_of_tendsto (hd.tendsto.mono_left nhdsWithin_le_nhds)
      (ha.mono fun s hs=>(hs u hu).1)
  have ht:T∈Ioc 0 T:=⟨w.long,le_rfl⟩
  have hT:=Ioc_subset_Icc_self ht
  have he:=w.reach ht (fun u hu=>hC u (Ico_subset_Icc_self hu))
  have hg:=w.fixed hT
  have hh:=h.height 0 ⟨w.long,w.short.le⟩
  exact ⟨trail p 0 T,⟨hg.toGood,hg.angle,hg.zero,by rw [h.score 0 (w.unit hT),mul_zero],hh.le⟩,hh,he.2,he.1⟩

theorem low (h:Summit p) (hq:p.q≤1/3):5<Focused.strength p:=by
  have ht:=h.tail
  unfold Params.k at ht
  unfold Focused.strength
  linarith only [ht,hq,mul_le_mul_of_nonneg_right hq h.pos.le]
theorem finish (h:Summit p) (hz:Touch 2 true f (codeP p)):Goal f:=by
  rcases le_or_gt p.q (1/3) with hq|hq
  · have hu:=Arch.high_quiet h.toSun h.angle h.away hq h.fair.ge
    exact ⟨p,h,low h hq,fun hh=>(h.toSun.emits h.pure hh).elim h.inactive (Arch.rear h.rest h.angle hu),hz⟩
  by_cases he:Shelf.room p p.A=0
  · have ha:p.A=Arch.port p:=by
      apply (eq_div_iff h.toSun.k_pos.ne').mpr
      unfold Shelf.room at he;linarith only [he]
    have hh:5<Focused.strength p:=(above h.toSun).mp ((Arch.hierarchy h.toSun hq).2.trans_eq ha.symm)
    exact ⟨p,h,hh,fun hu=>(h.toSun.emits h.pure hu).elim h.inactive (Arch.no_port h.rest h.angle he h.fair.ge),hz⟩
  exact (show Hill p from ⟨h,hq,he⟩).finish hz
end Spring

theorem safe_summit (h:Summit p) (hz:bud f p 0):
    ∃q,Summit q ∧ 5<Focused.strength q ∧ ¬circuit (model q) ∧ Touch 2 true f (codeP q):=
  Spring.finish h hz.touch

end Chambers.Ascend.Dune.Glade
