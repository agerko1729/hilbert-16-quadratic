import CrowdShoots261
import EllipticGeneric261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F M reachTime code key)
variable {f : Coeff} {a b t : ℝ} {s : Plane}

theorem shear_code {g k : Coeff} (hp : Pushes (Chart.shear g) (Chart.offset g) g k) (hn : g 9=0)
    (hh : key g≠0) : k 4≠0 := by
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hh))
  have he := right_ne_zero_of_mul hh
  have hq : k 3*g 10=g 3 := by
    apply mul_left_cancel₀ h₁
    have he := congrArg Prod.fst (hp.boundary (1,0))
    simp [Chart.shear,act,hom,hn] at he
    linear_combination he
  have hb : k 4*(g 10)^2=g 4*g 10+g 11*(g 10-2*g 3) := by
    have hr := congrArg Prod.fst (hp.boundary (1,1))
    have hk := congrArg Prod.fst (hp.boundary (-1,1))
    simp [Chart.shear,act,hom,hn] at hr hk
    linear_combination (hr-hk)/2-2*g 11*hq
  exact left_ne_zero_of_mul (hb.trans_ne he)

theorem TurnBase.nonflat (h : TurnBase f a b) (hv : code a f≠0) : (seen a f).B≠0 :=
  shear_code h.send h.axis (right_ne_zero_of_mul ((Node.Elliptic.extracts h.pre).symm.trans_ne hv))

def depthAt (a b : ℝ) (f : Coeff) (s : Plane) (t : ℝ) := depth a (F a b f t) s

def RegularTurn (a b : ℝ) (f : Coeff) (s : Plane) :=
  ∀t∈Ioc 0 (reachTime a b f),0≤depthAt a b f s t → F a b f t∈U ∨ code a (F a b f t)≠0

namespace Venture
variable (h : Venture a b f s)
include h
theorem reaches : Continuous (depthAt a b f s) :=
  continuous_iff_continuousAt.mpr (fun t=>
    ((h.base t).continuous_position s).snd.comp (Node.Elliptic.continuousF a b f).continuousAt)

theorem slope_end (ht : t∈Ioc 0 (reachTime a b f)) (hg : (seen a (F a b f t)).g<0) :
    0≤(seen a (F a b f t)).B := by
  have H (i : Fin 12) : ContinuousAt (fun u=> temp a (F a b f u) i) t :=
    (continuous_apply i).continuousAt.comp ((h.base t).continuous_temp.comp (Node.Elliptic.continuousF a b f).continuousAt)
  refine ge_of_tendsto ((H 4).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio t))) ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1),self_mem_nhdsWithin,
    ((H 6).eventually_lt_const hg).filter_mono nhdsWithin_le_nhds] with u hu hv hh
  have hv' := (show u<t from hv).trans_le ht.2
  exact (h.shoots ⟨hu.le,hv'.le⟩).sense (h.lower hv') hh

theorem other_clear (ht : t∈Ioc 0 (reachTime a b f)) (hy : 0<depthAt a b f s t) : Clear (F a b f t) 0 :=
  (h.shoots ⟨ht.1.le,ht.2⟩).free hy (h.slope_end ht)

theorem circuit_free (ht : t∈Ioc 0 (reachTime a b f)) (hy : 0<depthAt a b f s t) : ¬circuit (F a b f t) :=
  (h.other_clear ht hy).free (h.base _).inf (h.base _).dir (h.simple _) (h.filled _)
    ((h.fixed _ _).mpr h.rotor.base) (h.determinant_pos _) (h.safe ht)

theorem move (hk : RegularTurn a b f s) (ht : t∈Ioo 0 (reachTime a b f))
    (hy : 0≤depthAt a b f s t) : F a b f t∈U := by
  rcases hk t ⟨ht.1,ht.2.le⟩ hy with he|he
  · exact he
  have hn := h.lower ht.2
  have hv := h.shoots ⟨ht.1.le,ht.2.le⟩
  rcases hy.eq_or_lt with hy|hy
  · exact hv.align hy.symm hn.ne'
  exact (h.other_clear ⟨ht.1,ht.2.le⟩ hy).regular (hv.usable ((h.base t).nonflat he)) hv.simple hv.inf
    hn.ne' (h.circuit_free ⟨ht.1,ht.2.le⟩ hy) (h.forced ht)

theorem walk (hk : RegularTurn a b f s) (ht : t∈Ico 0 (reachTime a b f))
    (hy : ∀u∈Icc 0 t,0≤depthAt a b f s u) : JoinedIn U f (F a b f t) := by
  nth_rw 1 [←Node.Elliptic.start a b f]
  have hp := ((convex_Icc (𝕜:=ℝ) 0 t).isPathConnected (nonempty_Icc.mpr ht.1)).image (Node.Elliptic.continuousF a b f)
  apply (hp.joinedIn _ (mem_image_of_mem _ (left_mem_Icc.mpr ht.1)) _ (mem_image_of_mem _ (right_mem_Icc.mpr ht.1))).mono
  rintro _ ⟨u,hu,rfl⟩
  rcases hu.1.eq_or_lt with he|he
  · rw [←he,Node.Elliptic.start];exact h.regular
  exact h.move hk ⟨he,hu.2.trans_lt ht.2⟩ (hy _ hu)
end Venture
end Chambers.Fence.Crowd
