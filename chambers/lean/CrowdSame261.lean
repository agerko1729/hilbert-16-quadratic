import CrowdPacked261
import CrowdPooled261
import CrowdCount261

/-! Coverage of the all-source row of single-nest chambers. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {f : Coeff} {w : Binest.Data} {t : ℝ}

theorem count_single {m : Plane} (hz : vel f m=0)
    (he : ∀G, (field f).PeriodicOrbit G→FourCycles.Surrounds G m) :
    (field f).cycles.encard=(sizes f m).2 := by
  apply congrArg Set.encard
  exact Subset.antisymm (fun G hG=>⟨hG,(field_eval _ _).trans hz,he _ hG.1⟩) (fun _ hg=>hg.1)

theorem Sinks.size (h : Sinks w t) : (field (w.F t)).cycles.encard=1 :=
  (count_single h.mark.zero (fun _=>h.only)).trans
    (one h.mark h.low.ne (signed_low h.good h.mark.zero h.toRoots.sides.2.1 h.low.ne))

theorem Three.extract (hf : f∈U) (hp : profile f=(1,1,3,0)) :
    ∃w t,Sinks w t ∧ Compares f (w.F t) := by
  have hp' : row f := by simp only [profile,Zeros.counts,Prod.mk.injEq] at hp;unfold row;omega
  obtain ⟨w,t,k,h,ho,_⟩ := packed hp' hf
  have hh := k.kind
  rw [hp] at hh
  have hu := k.regular
  have hfin := Zeros.finite (regular_of_mem hu) (simple_of_mem hu)
  have hv : 0<(Zeros.sinks (w.F t)).ncard :=
    (ncard_pos (hfin.subset (fun _ hz=>hz.1))).mpr ⟨w.y,(h.poles t).2.2.2,(h.signs t).2.2.2,(h.node ho).1⟩
  have he : (Zeros.sources (w.F t)).ncard=0 := by
    simp only [profile,Node.swapSign,Zeros.counts,Prod.mk.injEq] at hh
    omega
  have hn (z : Plane) (hz : vel (w.F t) z=0) (hd : 0<det (w.F t) z) : tr (w.F t) z<0 := by
    apply (lt_or_gt_of_ne (trace_ne_zero hu z hz hd)).resolve_right
    intro ht
    have hv : 0<(Zeros.sources (w.F t)).ncard :=
      (ncard_pos (hfin.subset (fun _ hz=>hz.1))).mpr ⟨z,hz,hd,ht⟩
    omega
  have hl := hn _ (h.poles t).1 (h.signs t).1
  have hr := hn _ (h.poles t).2.1 (h.signs t).2.1
  rw [w.rateL h.A.ne'] at hl
  rw [w.rateR h.B.ne'] at hr
  exact ⟨w,t,⟨h,ho,by linarith only [(div_lt_iff₀ h.B).mp hr],by linarith only [(div_lt_iff₀ h.A).mp hl]⟩,k⟩

theorem Three.count (hf : f∈U) (hp : profile f=(1,1,3,0)) :
    (field f).cycles.encard=1 := by
  obtain ⟨w,t,h,k⟩ := Three.extract hf hp
  exact k.count.symm.trans h.size

theorem Three.same {x y : SecWeak.Row} (hx : profile x=(1,1,3,0)) (hy : profile y=(1,1,3,0)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨w,t,h,k⟩ := Three.extract x.2.1 hx
  obtain ⟨v,b,g,j⟩ := Three.extract y.2.1 hy
  exact (k.onward (linked h g)).same j

end Chambers.Fence.Crowd
