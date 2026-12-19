import PorticoFold261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
open Data (model score)
variable {z:Data} {e:ℝ} {d:Coeff}
def box (r:ℝ):=Icc (0:ℝ) r ×ˢ Icc (0:ℝ) r
lemma packed {P:Plane→Prop} (h:∀ᶠv in 𝓝 ((0,0):Plane),P v):∃r>0,∀v∈box r,P v:=by
  obtain ⟨r,hr,he⟩:=Metric.mem_nhds_iff.mp h
  refine ⟨r/2,half_pos hr,fun v hv=>he ?_⟩
  change dist v 0<r
  rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hv.1.1,abs_of_nonneg hv.2.1]
  exact (max_le hv.1.2 hv.2.2).trans_lt (half_lt_self hr)
lemma enclose {E:Type*} [TopologicalSpace E] {x:E} {P:E×Plane→Prop} (h:∀ᶠv in 𝓝 (x,(0,0)),P v):
    ∃r>0,∀ᶠe in 𝓝 x,∀v∈box r,P (e,v):=by
  rw [nhds_prod_eq] at h
  obtain ⟨M,hm,N,hn,he⟩:=eventually_prod_iff.mp h
  obtain ⟨r,hr,hq⟩:=packed hn
  exact ⟨r,hr,hm.mono fun e h _ hv=>he h (hq _ hv)⟩
def swiftFall (H:Signed (field f) 0) (z:Data) (q:Drop×ℝ):=
  AnalyticAt ℝ (front H) (index z q.1 q.2) ∧ swift (front H) z q.1 q.2<0
lemma shower (h:Quill u) (hz:score z<0) (H:Signed (field (model u)) 0):
    ∃r>0,∀ᶠe in 𝓝[>] (0:ℝ),∀ᶠg in 𝓝 (model u),∀v∈box r,swiftFall H z ((g,v),e):=by
  let L:=fun q:ℝ×Plane=>((model u,q.2),q.1)
  have hc:Continuous L:=by unfold L;fun_prop
  have hd:Tendsto (uncurry (index z)) (𝓝 ((model u,0,0),0)) (𝓝 (model u,0)):=by
    simpa [uncurry,index,glide_zero] using (si (z:=z)).continuous.tendsto ((model u,0,0),0)
  have hi:∀ᶠq:ℝ×Plane in 𝓝 (0,0,0),0<q.1→∀ᶠp in 𝓝 (L q),swiftFall H z p:=by
    have hr:=hc.tendsto (0,0,0)
    filter_upwards [hr.eventually (gale (z:=z) H),hr.eventually ((flutter (z:=z) H).eventually (by simp)),
      (continuous_snd.tendsto ((0,0,0):ℝ×Plane)).eventually (breeze h hz H),
      hr.eventually (eventually_eventually_nhds.mpr (hd.eventually (an_front H).eventually_analyticAt))] with q h₁ h₂ h₃ h₄ he
    exact h₄.and (h₂.continuousAt.eventually_lt_const ((h₁ he).trans_le h₃))
  obtain ⟨r,hr,hp⟩:=enclose hi
  refine ⟨r,hr,?_⟩
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with e he ht
  apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
  intro v hv
  have hh:Continuous (fun q:Drop=>(q,e)):=by fun_prop
  exact (hh.tendsto (model u,v)).eventually (he _ hv ht)
lemma lower_arc (hh:∀v∈box s,swiftFall H z ((g,v),e)) (ht:t∈Ioc 0 s) (hx:x∈Icc 0 s):
    front H (glide z g e t,x)<front H (g,x):=by
  have hD (t:ℝ) (ht:t∈Icc 0 s):HasDerivAt (fun t=>front H (glide z g e t,x)) (swift (front H) z (g,t,x) e) t:=
    timed (hh (t,x) ⟨ht,hx⟩).1.differentiableAt
  have he:StrictAntiOn (fun t=>front H (glide z g e t,x)) (Icc 0 s):=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun _ h=>(hD _ h).continuousAt.continuousWithinAt)
      (fun t h=>((hD t (interior_subset h)).deriv.trans_lt (hh (t,x) ⟨interior_subset h,hx⟩).2))
  simpa only [glide_zero] using he (left_mem_Icc.mpr (ht.1.le.trans ht.2)) ⟨ht.1.le,ht.2⟩ ht.1
end Local
end Chambers.Portico
