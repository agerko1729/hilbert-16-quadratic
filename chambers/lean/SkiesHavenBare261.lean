import SkiesHavenTrip261
import AscendValeRangeCore261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open FourCycles.Confinement (source_sign)
variable {m:Plane}
def Bare (f:Coeff) (m:Plane) (y:ℝ):=0<y∧(∀r∈Ioc 0 y,HasRay (field f) m r) ∧ δ (field f) m y<0
theorem Bare.stays (h:Bare f m y) (hz:vel f m=0) (ht:tr f m=0) (hd:0<det f m):
    ∀ᶠ v:Coeff×Plane in 𝓝 (f,m), vel v.1 v.2=0→Bare v.1 v.2 y:=by
  have he:=(field_eval f m).trans hz
  have hs:∀ᶠ v:Coeff×Plane in 𝓝 (f,m), ∀s∈Icc 0 y,vel v.1 v.2=0→0<s→HasRay (field v.1) v.2 s:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    rcases hs.1.eq_or_lt with eh|eh
    · subst s
      have hu:=Hopf.zeroTrace ht hd
      obtain ⟨H⟩:=hu.sectionFlow
      have hj:=((Hopf.params.comp continuous_fst).prodMk continuous_snd).tendsto ((f,m),(0:ℝ))
      filter_upwards [hj.eventually (FourCycles.Confinement.Hopf.hasRay H hu)] with z hh hv hg
      exact hh ((field_eval _ _).trans hv) hg
    filter_upwards [(Vale.passes he (h.2.1 _ ⟨eh,hs.2⟩)).2] with z hz _ _ using hz
  have hc:ContinuousAt (fun v:Coeff×Plane=>δ (field v.1) v.2 y) (f,m):=
    (Vale.passes he (h.2.1 _ ⟨h.1,le_rfl⟩)).1.continuousAt.comp_of_eq (show ContinuousAt (fun v:Coeff×Plane=>(v,y)) (f,m) by fun_prop) rfl
  filter_upwards [hs,hc.eventually_lt_const h.2.2] with z hj hv he
  exact ⟨h.1,fun s hs=>hj s (Ioc_subset_Icc_self hs) he hs.1,hv⟩

theorem Bare.wakes (h:Bare f m y) (hg:m∈(field f).good) (ht:0<tr f m):∃G,(field f).PeriodicOrbit G:=by
  rw [←field_trace] at ht
  obtain ⟨L,hL,hl⟩:=((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 y from Ioo_mem_nhdsGT h.1).and
    ((FourCycles.Confinement.source_sign hg ht).filter_mono nhdsWithin_le_nhds)).exists
  have hu (t:ℝ) (hs:t∈Icc L y):=h.2.1 t ⟨hL.1.trans_le hs.1,hs.2⟩
  have hc:ContinuousOn (δ (field f) m) (Icc L y):=
    fun t ht=>(((hu t ht).regular hg.1).1.sub analyticAt_id).continuousAt.continuousWithinAt
  obtain ⟨r,hr,he⟩:=intermediate_value_Icc' hL.2.le hc ⟨h.2.2.le,(hl (hu _ ⟨le_rfl,hL.2.le⟩)).le⟩
  obtain ⟨G,_,hG⟩:=(hu _ hr).orbit hg.1 (sub_eq_zero.mp he)
  exact ⟨G,hG.periodic⟩
theorem Bare.forces (h:Bare f m y) (hz:vel f m=0) (ht:tr f m=0) (hd:0<det f m):
    ∀ᶠ v:Coeff×Plane in 𝓝 (f,m), vel v.1 v.2=0→0<tr v.1 v.2→∃G,(field v.1).PeriodicOrbit G:=by
  have hg:∀ᶠ v:Coeff×Plane in 𝓝 (f,m),tr v.1 v.2^2<4*det v.1 v.2:=
    (Zeros.tr_continuous.pow 2).continuousAt.eventually_lt (continuous_const.mul Zeros.det_continuous).continuousAt (by
      change tr f m^2<4*det f m;rw [ht];linarith)
  filter_upwards [h.stays hz ht hd,hg] with z hh hv he hs
  exact (hh he).wakes ⟨(field_eval _ _).trans he,by rwa [field_trace,field_det]⟩ hs
end Chambers.Skies.Median.Haven