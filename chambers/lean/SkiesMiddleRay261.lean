import SkiesMiddlePaired261
import FourCycles.WeakReverse

/-! A lone periodic image about a strict source has
nonexpanding multiplier. Neutral contacts are included. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Ray
open FourCycles (Field Orbit Surrounds launch markRay rayReturn ReturnAt)
open FourCycles.Confinement (HasRay)
open FourCycles.Perko.Chart
abbrev Model := FourCycles.Perko.Chart
def Twice (F : Field) (m : Plane) := ∃G H,F.PeriodicOrbit G ∧ Surrounds G m ∧ F.PeriodicOrbit H ∧ Surrounds H m ∧ G≠H
def Cross (F : Field) (m : Plane) (x : ℝ) := HasRay F m x ∧ rayReturn F m x=x
variable {p : Model} {m : Plane} {x y a b : ℝ} {G : Orbit}
theorem of_periodic (he : p.field.eval m=0) (ho : p.field.PeriodicOrbit G) (hs : Surrounds G m) :
    ∃x, Cross p.field m x ∧ launch m x∈G := by
  obtain ⟨x,_,hx,hv⟩ := FourCycles.Confinement.launches ho hs
  have ha := hv true
  exact ⟨_,⟨FourCycles.Confinement.disk_return ho hs he p.hor_T hx ha _ ⟨hx,le_rfl⟩,
    FourCycles.rayReturn_eq hx (selfHit he hx ho hs ha)⟩,ha⟩
theorem Cross.realize (h : Cross p.field m x) (he : p.field.eval m=0) (hm : 0<m.2) :
    ∃G, G∩markRay m={launch m x} ∧ Surrounds G m ∧ ReturnAt p.field G (rayReturn p.field m) x := by
  obtain ⟨G,hG,hP⟩ := h.1.orbit he h.2
  have hi := h.1.hit
  rw [h.2] at hi
  obtain ⟨L,hl,hs,_⟩ := hit_loop he hm h.1.pos hi
  have hb : p.field.PeriodicOrbit (range L.z) := ⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩
  have hh := hP.1.eq_of_mem hb (show launch m x∈G∩markRay m from hG.symm ▸ mem_singleton _).1 hl
  exact ⟨G,hG,hh.symm ▸ hs,hP⟩
theorem Cross.twice (h : Cross p.field m x) (k : Cross p.field m y) (he : p.field.eval m=0)
    (hm : 0<m.2) (hne : x≠y) : Twice p.field m := by
  obtain ⟨G,hG,hx,hr⟩ := h.realize he hm
  obtain ⟨H,hH,hy,hs⟩ := k.realize he hm
  refine ⟨_,_,hr.1,hx,hs.1,hy,fun h=>?_⟩
  rw [h,hH] at hG
  exact hne (FourCycles.launch_injective m (singleton_injective hG.symm))
theorem Cross.inside (h : Cross p.field m x) (he : p.field.eval m=0)
    (hm : 0<m.2) (ht : 0<p.field.trace m) :
    ∃a,0<a ∧ a<x ∧ 0<rayReturn p.field m a-a ∧ ∀y∈Icc a x,HasRay p.field m y := by
  obtain ⟨G,hG,hs,hP⟩ := h.realize he hm
  have hv := (show launch m x∈G∩markRay m from hG.symm ▸ mem_singleton _).1
  have hi := FourCycles.Confinement.disk_return hP.1 hs he p.hor_T h.1.pos hv
  have hg := Sct.good_hit he hm (show x∈Ascend.hits p.field m from ⟨h.1,sub_eq_zero.mpr h.2⟩)
  have hn := FourCycles.Confinement.source_sign hg ht
  obtain ⟨a,ha,hd⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ),a∈Ioo 0 x from Ioo_mem_nhdsGT h.1.pos).and
    (hn.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a,ha.1,ha.2,hd (hi _ ⟨ha.1,ha.2.le⟩),fun _ hx=>hi _ ⟨ha.1.trans_le hx.1,hx.2⟩⟩

theorem between (he : p.field.eval m=0) (hr : ∀z∈Icc a b,HasRay p.field m z)
    (hab : a<b) (hp : (rayReturn p.field m a-a)*(rayReturn p.field m b-b)<0) :
    ∃x∈Ioo a b,Cross p.field m x := by
  let F := fun x=>rayReturn p.field m x-x
  have hc : ContinuousOn F (Icc a b) := fun t ht=>
    (((hr _ ht).regular he).1.continuousAt.sub continuousAt_id).continuousWithinAt
  have hv : 0∈F '' Icc a b := by
    rcases mul_neg_iff.mp hp with h|h
    · exact intermediate_value_Icc' hab.le hc ⟨h.2.le,h.1.le⟩
    exact intermediate_value_Icc hab.le hc ⟨h.1.le,h.2.le⟩
  obtain ⟨x,hx,he⟩ := hv
  exact ⟨x,⟨hx.1.lt_of_ne (fun e=>left_ne_zero_of_mul hp.ne (e.symm ▸ he)),
    hx.2.lt_of_ne (fun e=>right_ne_zero_of_mul hp.ne (e ▸ he))⟩,hr _ hx,sub_eq_zero.mp he⟩
theorem Cross.ceiling (h : Cross p.field m x) (he : p.field.eval m=0)
    (hm : 0<m.2) (ht : 0<p.field.trace m) (hn : ¬Twice p.field m) :
    deriv (rayReturn p.field m) x≤1 := by
  by_contra! hv
  obtain ⟨a,_,ha,hr,hA⟩ := h.inside he hm ht
  have hd := (((h.1.regular he).1.differentiableAt).hasDerivAt.sub (hasDerivAt_id' x)).deriv
  have hh : 0<deriv (fun y=>rayReturn p.field m y-y) x := hd.symm ▸ sub_pos.mpr hv
  have hb : ∀ᶠ y in 𝓝[<] x,y∈Ioo a x := Ioo_mem_nhdsLT ha
  obtain ⟨y,hy,hn'⟩ := (hb.and (Wheel.rising_sign hh (sub_eq_zero.mpr h.2)).2).exists
  obtain ⟨z,hz,hZ⟩ := between he (fun t ht=>hA t ⟨ht.1,ht.2.trans hy.2.le⟩) hy.1
    (mul_neg_of_pos_of_neg hr hn')
  exact hn (hZ.twice h he hm (hz.2.trans hy.2).ne)
end Chambers.Skies.Median.Ray