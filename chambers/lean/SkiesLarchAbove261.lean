import SkiesLarchFolds261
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

open Chambers.Affine
variable {m:Plane}
def Top (f:Coeff) (m:Plane) (y:ℝ):=0<y∧(∀r∈Ioc 0 y,HasRay (field f) m r) ∧ 0<δ (field f) m y
theorem Top.stays (h:Top f m y) (hz:vel f m=0) (ht:tr f m=0) (hd:0<det f m):
    ∀ᶠ v:Coeff×Plane in 𝓝 (f,m), vel v.1 v.2=0→Top v.1 v.2 y:=by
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
  filter_upwards [hs,hc.eventually_const_lt h.2.2] with z hj hv he
  exact ⟨h.1,fun s hs=>hj s (Ioc_subset_Icc_self hs) he hs.1,hv⟩


theorem above (h:Mark p) (hg:0<grade p) (hu:Cross p (vertex p) x)
    (hn:0≤deriv (δ p.field (vertex p)) x):∃R>x,Top (model p) (vertex p) R:=by
  obtain ⟨v,hv,hh⟩:=Duets.longer hu
  obtain ⟨R,hR,hr⟩:=((fold_right h hg hu hn).and (Ioo_mem_nhdsGT hv)).exists
  refine ⟨_,hr.1,?_⟩
  unfold Top;rw [model_field]
  exact ⟨hu.ray.pos.trans hr.1,fun t ht=>hh t ⟨ht.1,ht.2.trans hr.2.le⟩,hR⟩
theorem Sap.before (h:Sap v p) (hx:Cross p (vertex p) x) (hy:Top (model p) (vertex p) y):y≤x:=by
  by_contra! hh
  unfold Top at hy;rw [model_field] at hy
  have he(t)(ht:t∈Icc x y):=hy.2.1 _ ⟨hx.ray.pos.trans_le ht.1,ht.2⟩
  obtain ⟨r,hr,hg,hd⟩:=FourCycles.One.Stable.find_cross true (f:=δ p.field (vertex p)) hh
    (fun r hr=>((he r hr).regular hx.zero).1.sub analyticAt_id) ⟨(sub_eq_zero.mpr hx.fix).le,hy.2.2.le⟩
  exact (h.falls r ⟨hx.zero,hx.pos,he _ hr,sub_eq_zero.mp hg⟩).not_ge hd
theorem before_up (h:Mark p) (hg:0<grade p) (hu:Cross p (vertex p) x)
    (hn:0≤deriv (δ p.field (vertex p)) x) (hy:Vale.Core p (vertex p) y) (he:x<y):False:=by
  rcases hn.eq_or_lt with hi|hi
  · exact before_fold h hg hu hi.symm hy he
  obtain ⟨R,hR,hr⟩:=((fold_right h hg hu hn).and (Ioo_mem_nhdsGT he)).exists
  obtain ⟨B,hB,hb⟩:=((Wheel.rising_sign hi (sub_eq_zero.mpr hu.fix)).2.and (Ioo_mem_nhdsLT hu.ray.pos)).exists
  obtain ⟨L,hL,hl⟩:=Vale.up_test h hg hb.1
  have hu:Gorge (model p) (vertex p) L B R y:=by
    constructor
    · unfold Bare;rw [model_field];exact hy
    · exact hL.1
    · exact hL.2
    · exact hb.2.trans hr.1
    · exact hr.2
    · rw [model_field];exact hl
    · rw [model_field];exact hB
    rw [model_field];exact hR
  exact hu.weak ((evalu ..).symm.trans h.zero) ((Ascend.trace ..).symm.trans h.weak)
    (by rw [←field_det,model_field];exact h.positive) (by simp [Chart.Rect,model]) h.range.1
end Chambers.Skies.Median.Haven.Larch