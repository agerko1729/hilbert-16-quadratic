import SurgeSpan261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
open Wheel.Wash
variable {G:Set Plane}
variable {y s:ℝ} {f:Coeff}
theorem Rail.inside (h:Rail q C y r m s) (c:Carries f q C r m) (ht:t∈Ioc 0 s)
    (ho:(field (F q C r)).PeriodicOrbit G) (hp:FourCycles.Surrounds G m)
    (hk:peg y∈Wheel.inner (circle m G)):
    peg y∈Wheel.inner (Affine.act (mat q C (r,t)) '' circle m G):=by
  have hh:=guard (Loaded_good c.loaded) (orient c.loaded.pos) ho hp
  have hd (u:ℝ) (hu:u∈Icc 0 t):Clear q C (r,u):=(h u ⟨hu.1,hu.2.trans ht.2⟩).clear
  have hc:ContinuousOn (fun u=>spot q C (r,u) y) (Icc 0 t):=by
    intro u hu
    exact ((contSpot (y:=y) (hd u hu)).comp_of_eq (stepD (r,u)).continuousAt rfl).continuousWithinAt
  have hx:spot q C (r,t) y∈Wheel.inner (circle m G):=by
    apply carry hh hc ((first_spot c.area).symm ▸ hk) ht.1.le
    intro u hu hv
    have ha:=hd u (Ioc_subset_Icc_self hu)
    have hb:=image_rim (mat q C (r,u)) (direct ha).ne' hv
    rw [overlap ha] at hb
    have hm:= (h u ⟨hu.1.le,hu.2.trans ht.2⟩).sees
    exact hm.2.not_ge ((h.bay c ⟨hu.1,hu.2.trans ht.2⟩ ho hp).maximum hm.1.pos hb).le
  have ha:=hd t ⟨ht.1.le,le_rfl⟩
  rw [←overlap (y:=y) ha,image_inner _ (direct ha).ne']
  exact hx
theorem Rail.loads (h:Rail q C y r m s) (c:Carries f q C r m) (hw:Wing q C r m y) (ht:t∈Ioc 0 s):
    Corners.Loaded 2 (F q C (move q C (r,t))) (send q C (r,t) m):=by
  have ha:=h t (Ioc_subset_Icc_self ht)
  have hy:0<y:=ha.sees.1.pos
  obtain ⟨b,hb,hle⟩:=hw
  have hg:=Loaded_good c.loaded
  obtain ⟨G,hG,hr⟩:=hb.1.orbit hg.1 (sub_eq_zero.mp hb.2)
  have hz:FourCycles.launch m b∈G:=(hG.symm.subset (mem_singleton _)).1
  have hp:FourCycles.Surrounds G m:=(scene c.area.small hg).surround hr.periodic
  have hv:=Wheel.Wash.inside hg (horizon (chart q C r)) (orient c.loaded.pos) hr.periodic hp hz hy hle
  have H:=h.bay c ht hr.periodic hp
  have hu:=h.inside c ht hr.periodic hp hv
  let u:=move q C (r,t)
  let n:=send q C (r,t) m
  have hl:1<K u:=ha.clear.long
  have hh:=range_small c.area hl
  have he:vel (F q C u) n=0:=(field_eval ..).symm.trans H.good.1
  have hf: (field (F q C u)).trace n<0:=(field_trace ..).trans_lt (negative hh he (h.beyond c ht))
  obtain ⟨l,z,h₁,h₂⟩:=H.both hf hy hu ha.sees.2
  exact double_pair hh ((zero_lt_one.trans hl).trans (h.beyond c ht)) hf.ne H.good h₁ h₂ le_rfl
end Sweep
end Chambers.Rock.Surge