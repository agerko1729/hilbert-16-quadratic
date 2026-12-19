import AscendDuneLimit261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open WideLast (tail tail_le)
structure Tide (n : ℕ) (b : Bool) (v : Shelf.Site) (m : Plane) where
  mark : Shelf.Site → Plane
  analytic : AnalyticAt ℝ mark v
  origin : mark v=m
  series : ℕ → Shelf.Site
  curve : Tendsto series atTop (𝓝 v)
  places : ∀i,∃z,Backing n b (param (series i)) (mark (series i)) z

theorem Good.tide (h : Good (param v)) (hy : 0<m.2) (he : (param v).field.eval m=0)
    (hs : ∃ᶠ w in 𝓝 v,Rig n b (param w)) : Nonempty (Tide n b v m) := by
  have h₀ := (evalu ..).symm.trans he
  obtain ⟨a,ha,hr,hz,_⟩ := Shelf.branch h.left hy he ((determinant ..).trans_gt (h.pure _ h₀))
  have hh : 0<(a v).2 := by rw [ha];exact hy
  have hi : ∃ᶠ w in 𝓝 v,∃z,Backing n b (param w) (a w) z :=
    (hs.and_eventually (hz.and (hr.continuousAt.snd.eventually_mem (Ioi_mem_nhds hh)))).mono (by
      rintro w ⟨⟨u,z,hu⟩,he,hy⟩
      exact ⟨z,(hu.toSun.upper_eq hu.pure hy he hu.up hu.zero) ▸ hu⟩)
  obtain ⟨w,hw,hv⟩ := mem_closure_iff_seq_limit.mp (mem_closure_iff_frequently.mpr hi)
  exact ⟨⟨a,hr,ha,w,hv,hw⟩⟩

theorem Good.known (h : Good (param v)) (hy : 0<m.2) (he : (param v).field.eval m=0)
    (hs : ∃ᶠ w in 𝓝 v,Rig n b (param w)) (hr : model (param v)∈U)
    (ht : side b ((param v).field.trace m)) : Rig n b (param v) := by
  have h₀ := (evalu ..).symm.trans he
  obtain ⟨a⟩ := h.tide hy he hs
  have hc := (Capture.upper _ hr).mark hr h₀
  have hm : Tendsto (fun w=>(model (param w),a.mark w)) (𝓝 v) (𝓝 (model (param v),m)) := by
    simpa only [a.origin] using ((Shelf.works h.left).prodMk a.analytic.continuousAt).tendsto
  obtain ⟨i,hi⟩ := ((hm.comp a.curve).eventually hc).exists
  obtain ⟨_,hx⟩ := a.places i
  have hc := (hi ((evalu ..).symm.trans hx.zero)).symm.trans hx.count
  obtain ⟨z,hz,h₁⟩ := h.rear
  exact ⟨m,z,⟨⟨h.toSun,hr,h.pure,hy,he,hz,h₁,hc⟩,ht,h.back h₁ hz⟩⟩

theorem Tide.approach (a : Tide n b v m) (h : Good (param v)) (hy : 0<m.2) (he : (param v).field.eval m=0)
    (hh : ¬circuit (model (param v))) (r : ℕ → ℝ)
    (hr : ∀i,Cross (param (a.series i)) (a.mark (a.series i)) (r i)) :
    ∃ x,Tendsto r tail (𝓝 x) ∧ ((x=0 ∧ (param v).field.trace m=0) ∨ Cross (param v) m x) := by
  have ht := a.curve.mono_left tail_le
  have hm := a.analytic.continuousAt.tendsto.comp ht
  rw [a.origin] at hm
  exact limit_cross ((Shelf.works h.left).tendsto.comp ht) hm h.toSun h.pure hh he hy (Eventually.of_forall hr)

theorem Backing.right_sign (h : Backing 1 true c m z) (hr : Cross c m x)
    (hy : x<y) (hs : ∀t∈Icc x y,HasRay c.field m t) : 0<Δ c m y := by
  obtain ⟨w,hw,hv⟩ := h.rises
  rw [h.toGlass.ones hw hr] at hv
  by_contra! hn
  obtain ⟨t,ht,h₀,h₁⟩ := find_cross false (f:=Δ c m) hy
    (fun t ht=>((hs t ht).regular h.zero).1.sub analyticAt_id) ⟨(sub_eq_zero.mpr hr.fix).ge,hn⟩
  exact (hv t ht.1 ⟨h.zero,h.up,hs _ ht,sub_eq_zero.mp h₀⟩).not_ge h₁
end Chambers.Ascend.Dune
