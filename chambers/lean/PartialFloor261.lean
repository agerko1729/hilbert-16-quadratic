import PartialEdge261
import Rail261

/-! A horizontal invariant line without saddles misses the
closed region enclosed by the guard. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p : Plane} {z : ℝ → Space} {s : ℝ}

def Horizontal (f : Coeff) := ∀ p, (vel f p).2 = p.1*(p.2+1)

theorem Horizontal.stays (h : Horizontal f) (hz : Trajectory f z) (hw : 0 < (z 0).2)
    (he : (affine (z 0)).2 = -1) (hs : 0 ≤ s) : (affine (z s)).2 = -1 := by
  let u := fun t => (affine (z t)).2 + 1
  let c := fun t => (z t).2*(affine (z t)).1
  have hu (t : ℝ) : HasDerivAt u (c t * u t) t := by
    have hh : HasDerivAt (fun t => (affine (z t)).2)
        ((z t).2*(vel f (affine (z t))).2) t := (hz.affine_rate (hz.height_pos hw t).ne').snd
    rw [h,←mul_assoc] at hh
    exact hh.add_const 1
  have hc : Continuous c := by
    have ht : Continuous z := continuous_iff_continuousAt.mpr (fun t => (hz.ode t).continuousAt)
    exact ht.snd.mul (affine_cont hz hw).fst
  have h₀ : u 0 = 0 := by simp [u,he]
  obtain ⟨_,_,hh⟩ := weighted hs hc.continuousOn (fun t _ => ⟨_,hu t,le_rfl⟩)
  obtain ⟨v,_,hg⟩ := weighted (v:=fun t => -u t) hs hc.continuousOn
    (fun t _ => ⟨_,(hu t).neg,by rw [mul_neg]⟩)
  change -u s ≤ v*(-u 0) at hg
  simp only [h₀,neg_zero,mul_zero] at hh hg
  unfold u at hh hg; linarith only [hh,hg]

theorem Guard.no_floor (h : Guard g K) (hh : Horizontal g)
    (hm : ∀ p ∈ rim K, p.2 = -1 → vel g p ≠ 0) (hp : p ∈ closure (inner K)) : p.2 ≠ -1 := by
  intro he
  let F := closure (inner K) ∩ {p | p.2 = -1}
  have hc : IsCompact F := h.compact_inner.inter_right (isClosed_eq continuous_snd continuous_const)
  obtain ⟨q,hq,hmax⟩ := hc.exists_isMaxOn ⟨p,hp,he⟩ continuous_fst.continuousOn
  have hy : q.2 = -1 := hq.2
  have hr : q ∈ rim K := by
    rcases h.closure_cases hq.1 with hq|hq
    swap; · exact hq
    have ht : Continuous (fun x : ℝ => (x,q.2)) := by fun_prop
    have hs : ∀ᶠ x in 𝓝[>] q.1, (x,q.2) ∈ inner K :=
      (ht.continuousAt.eventually ((inner_open h.finiteSize.isClosed).mem_nhds hq)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨x,hx,hx'⟩ := (hs.and self_mem_nhdsWithin).exists
    exact (not_lt_of_ge (hmax (show (x,q.2) ∈ F from ⟨subset_closure hx,hy⟩)) hx').elim
  have hv := hm _ hr hy
  have hs := (h.moving hr).resolve_right hv
  have ht : 0 < (vel g q).1 := by simpa [spin,wedge,hh q,hy] using hs
  obtain ⟨z,hz,hw,he,hu⟩ := h.rim_through hr hv
  have hd : HasDerivAt (fun t => (affine (z t)).1) ((z 0).2*(vel g q).1) 0 := by
    rw [←he]; exact (hz.affine_rate hw.ne').fst
  obtain ⟨t,ht,ht'⟩ := ((steps_up hd (congrArg Prod.fst he) (mul_pos hw ht)).and self_mem_nhdsWithin).exists
  have he' := hh.stays hz hw (by rwa [he]) (show 0 < t from ht').le
  exact ht.not_ge (hmax ⟨Guard.rim_closure (hu t),he'⟩)

theorem Guard.above (h : Guard g K) (hh : Horizontal g)
    (hm : ∀ p ∈ rim K, p.2 = -1 → vel g p ≠ 0) (hp : p ∈ closure (inner K)) : -1 < p.2 := by
  by_contra! he
  have ht := he.lt_of_ne (h.no_floor hh hm hp)
  have hs : (-p.2)⁻¹ ∈ Ico (0:ℝ) 1 := by
    have h : 1 < -p.2 := by linarith only [ht]
    exact ⟨(inv_pos.mpr (zero_lt_one.trans h)).le,inv_lt_one_of_one_lt₀ h⟩
  let q := (-p.2)⁻¹ • p
  have hq : q ∈ inner K := by
    intro u hu; unfold q; rw [smul_smul]
    exact h.clear_open_chord hp ⟨mul_nonneg hu.1 hs.1,(mul_le_of_le_one_left hs.1 hu.2).trans_lt hs.2⟩
  apply h.no_floor hh hm (subset_closure hq)
  simp [q,show p.2 ≠ 0 by linarith only [ht]]

end Chambers.Wheel
