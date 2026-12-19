import AscendValeLower261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}


variable {I J T : ℝ} {F : ℝ → Patch} {a : ℝ → Plane}

theorem continues (hJ : 0<J) (hF : ContinuousOn F (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T))
    (h₀ : tall (form (F 0)) (a 0) J)
    (hu : ∀ t∈Ioc 0 T,Under (form (F t)) (a t) I J)
    (hc : ∀ t∈Ioc 0 T,Area (form (F t)) →
      (∀ s∈Ico 0 t,tall (form (F s)) (a s) J) → ¬circuit (model (form (F t)))) :
    ∀ t∈Icc 0 T,tall (form (F t)) (a t) J := by
  let V := {t∈Icc 0 T | ¬tall (form (F t)) (a t) J}
  have hv : IsClosed V := by
    rw [←closure_subset_iff_isClosed]
    intro t ht
    have hm : t∈Icc 0 T := closure_minimal (fun _ h=>h.1) isClosed_Icc ht
    refine ⟨hm,fun h=>?_⟩
    obtain ⟨x,hx,hlim⟩ := mem_closure_iff_seq_limit.mp ht
    have hl : Tendsto x atTop (𝓝[Icc 0 T] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall fun n=>(hx n).1⟩
    have hw := (((model_cont h.2.1.toIndex).tendsto.comp ((hF _ hm).tendsto.comp hl)).prodMk_nhds
      ((ha _ hm).tendsto.comp hl))
    obtain ⟨n,L,R,hL,hR,hret,hp⟩ := ((h.test (half_pos hJ) (half_lt_self hJ)).keep
      (q:=fun n=>form (F (x n))) h.2.2.2.choose.low.zero (half_lt_self hJ) hw tendsto_const_nhds tendsto_const_nhds).exists
    have hs : 0<x n := (hx n).1.1.lt_of_ne fun he=>(hx n).2 (he ▸ h₀)
    exact (hx n).2 ((hu _ ⟨hs,(hx n).1.2⟩).make
      ⟨R,hR,fun y hy=>hret y ⟨(hL.trans (half_lt_self hJ)).le.trans hy.1,hy.2⟩,hp⟩)
  intro t ht
  by_contra hn
  obtain ⟨x,hx,hmin⟩ := (isCompact_Icc.of_isClosed_subset hv (fun _ h=>h.1)).exists_isLeast ⟨t,ht,hn⟩
  have hp : 0<x := hx.1.1.lt_of_ne fun he=>hx.2 (he ▸ h₀)
  have hi := hu x ⟨hp,hx.1.2⟩
  have hh (s : ℝ) (hs : s∈Ico 0 x) : tall (form (F s)) (a s) J :=
    by_contra fun hn => hs.2.not_ge (hmin ⟨⟨hs.1,hs.2.le.trans hx.1.2⟩,hn⟩)
  have hx' : x∈closure (Ico 0 x) := by rw [closure_Ico hp.ne];exact ⟨hp.le,le_rfl⟩
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp hx'
  have hl : Tendsto z atTop (𝓝[Icc 0 T] x) := tendsto_nhdsWithin_iff.mpr
    ⟨hlim,Eventually.of_forall fun n=>⟨(hz n).1,(hz n).2.le.trans hx.1.2⟩⟩
  let q := fun n=>form (F (z n))
  have he := (hF _ hx.1).tendsto.comp hl
  have hg := Area.closed (q:=q) hi.index he (Eventually.of_forall fun n=>(hh _ (hz n)).2.1)
  have hw := ((model_cont hi.index).tendsto.comp he).prodMk_nhds ((ha _ hx.1).tendsto.comp hl)
  apply hx.2
  exact tall.closed (l:=Peak.tail) (q:=q) (hi.tests hg (hc _ ⟨hp,hx.1.2⟩ hg hh)) hg
    (hw.mono_left Peak.tail_le) tendsto_const_nhds (fun n=>hh _ (hz n))

end Chambers.Ascend.Basin.Vale
