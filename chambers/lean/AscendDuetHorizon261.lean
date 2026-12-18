import AscendDuetChoices261
import AscendDuetCompact261

/-! The greatest accessible ordinate on a bare-source sheet. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
variable {p : Params} {m : Plane} {c R : ℝ}

structure Horizon (p : Params) (m : Plane) : Prop extends Band p where
  box : ∃b,FullBox p b
  short : Short p
  zero : p.field.eval m=0
  above : p.A≤m.2
  safe : ¬Nonempty (Flight p)
  greatest : ∀ v a c R, Bare (fit p v) a c R → v.1≤p.A
  near : ∃(v : ℕ → Base) (a : ℕ → Plane) (c R : ℕ → ℝ), Tendsto v atTop (𝓝 (base p)) ∧
      Tendsto a atTop (𝓝 m) ∧ ∀ n,Bare (fit p (v n)) (a n) (c n) (R n)

theorem maximize (h : Bare p m c R) : ∃p a,Horizon p a := by
  have hh : base p∈choices p := ⟨le_rfl,m,c,R,h⟩
  have hc := ((compact_fullBody p (edge p)).image (lift_cont p)).of_isClosed_subset
    isClosed_closure (compact_choices (p:=p))
  obtain ⟨u,hu,hmax⟩ := hc.exists_isMaxOn ⟨base p,subset_closure hh⟩ continuous_fst.continuousOn
  have hv : p.A≤u.1 := hmax (subset_closure hh)
  obtain ⟨b,hb⟩ := h.box
  obtain ⟨B,hB⟩ := hb.decode (compact_choices hu)
  have w := closed_band h.toLargerSide hu hB
  obtain ⟨v,hv',ht⟩ := mem_closure_iff_seq_limit.mp hu
  choose a x y ha using fun n => (hv' n).2
  obtain ⟨z,φ,hφ,hz⟩ := mark_subseq ht w.toLargerSide.infinity (fun n => (ha n).cross.zero)
  have hy := ht.comp hφ.tendsto_atTop
  obtain ⟨hz',hg,hs,hl⟩ := projection_bare hB w hy hz (fun n => ha (φ n))
  refine ⟨fit p u,z,w,⟨_,hB⟩,hl,hz',hg,hs,?_,v ∘ φ,a ∘ φ,x ∘ φ,y ∘ φ,hy,hz,fun n => ha (φ n)⟩
  intro t a c R hh
  rcases le_or_gt t.1 p.A with ht|ht
  · exact ht.trans hv
  exact hmax (subset_closure (show t∈choices p from ⟨ht.le,a,c,R,hh⟩))

variable (h : Horizon p m)
include h
theorem Horizon.well : Well p m := h.box.choose_spec.upper_well h.toLargerSide h.short h.zero h.above
theorem Horizon.beta : 0<p.β := h.box.choose_spec.beta
theorem Horizon.nonneg : 0≤p.field.trace m := by
  have h₁ := h.well.upper
  have h₂ := sub_nonneg.mpr h.above
  rw [Params.mark_trace h.toLargerSide.hp h₁ h.zero,Params.h]
  positivity

def Limits (p : Params) (m : Plane) : Set ℝ := {r | (r=0 ∧ p.field.trace m=0) ∨ Cross p m r}

theorem Horizon.tight {ι : Type*} {l : Ultrafilter ι} {v : ι → Base} {a : ι → Plane} {r : ι → ℝ}
    (hv : Tendsto v l (𝓝 (base p))) (hm : Tendsto a l (𝓝 m)) (hr : ∀i,Cross (fit p (v i)) (a i) (r i)) :
    ∃x,Tendsto r l (𝓝 x) ∧ x∈Limits p m :=
  roof_limit_ray ((fit_cont p).continuousAt.tendsto.comp hv) hm h.box.choose_spec h.toLargerSide h.short h.zero h.above h.safe hr

theorem Horizon.limits : (Limits p m).Nonempty := by
  obtain ⟨v,a,c,R,hv,hm,hc⟩ := h.near
  obtain ⟨x,_,hx⟩ := h.tight (hv.mono_left WideLast.tail_le) (hm.mono_left WideLast.tail_le) (fun n => (hc n).cross)
  exact ⟨x,hx⟩

end Chambers.Ascend.Duets
