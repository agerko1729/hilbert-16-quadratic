import SkiesSigned261
import TrineGuard261
import WheelSafe261

/-! Reversing all edges preserves the full network support
and its pivot. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Lift
variable {f g : Coeff} {p : Plane} (N : Network f)

def reversed : Network (-f) where
  knots := N.knots
  inhabit := N.inhabit
  go a ha b hb := by
    have hh {x y : Space} (h : graphOn f N.knots x y) : graphOn (-f) N.knots y x :=
      ⟨h.2.1,h.1,by simpa only [neg_one_smul] using reverse_edge h.2.2⟩
    have ht {x y : Space} (h : Relation.TransGen (graphOn f N.knots) x y) :
        Relation.TransGen (graphOn (-f) N.knots) y x := by
      induction h with
      | single h => exact .single (hh h)
      | tail _ e ih => exact ih.head (hh e)
    exact ht (N.go b hb a ha)

private theorem sub (M : Network g) (hk : N.knots=M.knots) (he : g= -f) : N.support ⊆ M.support := by
  subst g
  rintro _ (h|⟨a,b,z,e,t,rfl⟩)
  · exact M.knot_mem (hk ▸ h)
  have hh : M.Track b a (fun t => z (-t)) := ⟨⟨reverseTrack e.orbit,
    e.stop.comp tendsto_neg_atBot_atTop,e.start.comp tendsto_neg_atTop_atBot⟩,hk ▸ e.right,hk ▸ e.left⟩
  simpa using M.track_mem hh (-t)

theorem reversed_support : (reversed N).support=N.support := by
  exact Subset.antisymm (sub _ N rfl (neg_neg f).symm) (sub N _ rfl rfl)

variable {N}
theorem reversed_pivot (h : N.Pivot p) : (reversed N).Pivot p := by
  refine ⟨by rw [Node.neg_vel,h.zero,neg_zero],by rw [Node.neg_tr,neg_sq,Node.neg_det];exact h.focus,?_,?_⟩
  · unfold Network.Uncut Network.Sided;rw [reversed_support];exact h.uncut
  intro a ha hd hn
  rw [Node.neg_vel,neg_eq_zero] at ha
  rw [Node.neg_det] at hd
  unfold Network.Sided;rw [reversed_support];exact h.others a ha hd hn

def translated (f : Coeff) (p : Plane) := change Id2 (-p) f
theorem push (f : Coeff) (p : Plane) : Pushes Id2 (-p) f (translated f p) :=
  change_spec _ _ _ (by norm_num [Id2,determinant,wedge])

theorem shift_vel (f : Coeff) (p q : Plane) : vel (translated f p) q=vel f (q+p) := by
  simpa [act_id,add_assoc] using (push f p).forward (q+p)
theorem shift_hom (f : Coeff) (p q : Plane) : hom (translated f p) q 0=hom f q 0 := by
  simpa only [act_id] using (push f p).boundary q
theorem shift_tr (f : Coeff) (p : Plane) : tr (translated f p) 0=tr f p := by
  simpa only [act_id,add_neg_cancel] using ((push f p).eigenvalues p).1
theorem shift_det (f : Coeff) (p : Plane) : det (translated f p) 0=det f p := by
  simpa only [act_id,add_neg_cancel] using ((push f p).eigenvalues p).2

theorem network_frame (h : N.Pivot p) (hy : 0 < Network.sense f p) :
    ∃ K, Framed (translated f p) K (extFrame Id2 (-p) '' N.support) := by
  exact framed h (push f p) (by rw [act_id,add_neg_cancel]) (by simpa [Id2,determinant,wedge] using hy)

end Chambers.Skies
