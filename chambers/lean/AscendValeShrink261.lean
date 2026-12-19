import AscendValePace261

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

open FourCycles.Focus.General
open Peak (tail)
variable {f : Coeff} {b : Bool}
def Septic (p : Params) := Hopf.first (model p) (vertex p)=0 ∧ Focused.strength p=5

theorem Parcel.collapse (h : Parcel) (he : Mark h.chart) (hv : h.src=vertex h.chart)
    (hc : Tendsto (fun n => (h.nests n).c) tail (𝓝 0))
    (hr : Tendsto (fun n => (h.nests n).r) tail (𝓝 0)) : Septic h.chart := by
  have ht : h.chart.field.trace h.src=0 := hv.symm ▸ he.weak
  have hz := Hopf.zeroTrace (h.origin_trace ht) h.origin_det
  have hf : Hopf.first (model h.chart) h.src=0 := by
    by_contra hn
    have hh := h.survives ht (.inl ⟨rfl,ht⟩) hc hn
    exact hh.ray.pos.false
  have hf' : Hopf.first (model h.chart) (vertex h.chart)=0 := hv ▸ hf
  refine ⟨hf',he.strength.eq_or_lt.resolve_right ?_ |>.symm⟩
  intro hs
  have hd : D4 (mode (field (model h.chart)) h.src)=0 := by simpa [Hopf.first] using hf
  have hs' : Hopf.second (model h.chart) h.src<0 := hv.symm ▸ he.second hf' hs
  obtain ⟨R,hR,hu⟩ := Hopf.upper (order hz (F6 _ hd) hs'.ne) hz h.origin_zero
  have hl := squeeze_zero (fun n => (h.nests n).low.ray.pos.le) (fun n => (h.nests n).lc.le) hc
  have h₁ := Parcel.contracts ht hR hl (fun n => (h.nests n).low)
  have h₂ := Parcel.contracts ht hR hc (fun n => (h.nests n).mid)
  have h₃ := Parcel.contracts ht hR hr (fun n => (h.nests n).high)
  obtain ⟨n,hh,ha,hb,hc⟩ := ((h.tail_lands.eventually hu).and (h₁.and (h₂.and h₃))).exists
  let z := h.nests n
  let X := Set.range z.low.L.z
  let Y := Set.range z.mid.L.z
  let Z := Set.range z.high.L.z
  have hxy : X≠Y := Last.separated _ _ z.lc.ne
  have hyz : Y≠Z := Last.separated _ _ z.cr.ne
  have hxz : X≠Z := Last.separated _ _ (z.lc.trans z.cr).ne
  have hb' : ({X,Y,Z} : Set FourCycles.Orbit).encard=3 := by
    rw [encard_insert_of_notMem (by simp [hxy,hxz]),encard_pair hyz]
    norm_num
  have hs : {X,Y,Z}⊆Hopf.small (h.arrival n).1 (h.a n) R := by
    exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hzero : vel (h.arrival n).1 (h.arrival n).2=0 := (evalu _ _).symm.trans z.low.zero
  have hh := (encard_mono hs).trans (hh hzero)
  rw [hb'] at hh
  norm_num at hh

end Chambers.Ascend.Basin.Vale
