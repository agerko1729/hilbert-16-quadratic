import CrowdKept261

/-! Cardinality restrictions on the four-equilibrium
one-direction source rows. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {x : SecWeak.Row} {w : Binest.Data} {t : ℝ} {m : Plane}

theorem several (hx : row x) : 2≤(Zeros.sources x).ncard := by
  obtain ⟨w,t,m,⟨a,b⟩,h,hj,hi⟩ := kept hx
  have ht := hi.time
  rw [tr_orient] at ht
  have he := profile_eq (mk_eq_of_joined hj.joined_subtype)
  change profile (orient (a,b) x.val)=profile (w.F t) at he
  cases a
  · have hu := (h.signs.resolve_right (fun hv=>hv.1.not_gt ht)).2
    cases b <;> simp only [orient,Bool.false_eq_true,↓reduceIte,SecWeak.profile_flip] at he
    all_goals simp only [profile,Zeros.counts,Prod.mk.injEq] at he;omega
  have hu := (h.signs.resolve_left (fun hv=>hv.1.not_gt (neg_pos.mp ht))).2
  cases b <;> simp only [orient,Bool.false_eq_true,↓reduceIte,SecWeak.profile_flip,Node.neg_profile] at he
  all_goals simp only [profile,Zeros.counts,Node.swapSign,Prod.mk.injEq] at he;omega

theorem row_types (hx : row x) : profile x=(1,1,3,0) ∨ profile x=(1,1,2,1) := by
  have ht := several hx
  unfold row at hx
  simp only [profile,Zeros.counts,Prod.mk.injEq]
  omega

theorem Kept.cap (h : Kept w t m) :
    (field (w.F t)).cycles.encard=1 ∨ m=w.a ∧ t<0 ∧ tr (w.F t) w.a<0 := by
  rcases h.splits with ⟨rfl,hs⟩|⟨rfl,hs⟩
  · rcases lt_or_gt_of_ne h.upper with ht|ht
    · rcases lt_or_gt_of_ne h.tilt with hb|hb
      · exact .inr ⟨rfl,hb,ht⟩
      obtain ⟨G,hG,_,hm⟩ := h.has
      exact (absent h.oval hb (h.toRoots.full t) (h.toRoots.poles t).1 h.toRoots.sides.1 ht
        (carries_iff.mpr ⟨G,hG.1,hm⟩)).elim
    left
    have hu := h.oval.strict h.tilt (h.toRoots.poles t).1 h.toRoots.sides.1 ht
      (fun n hn hy=>(h.toRoots.lower hn hy.le).symm ▸ hs.le)
    have hd : ((field (w.F t)).nest w.a).Subsingleton := by
      change ((field (w.chart t).make).nest w.a).Subsingleton
      rw [Tests.spec] at hu ⊢
      exact hu.subsingle h.toRoots.sides.1
    exact h.alone.trans (le_antisymm (encard_le_one_iff_subsingleton.mpr hd) (one_le_encard_iff_nonempty.mpr h.has))
  left
  have ht := hs
  rw [w.rateR h.B.ne'] at ht
  have hb : 0<t := by linarith only [(div_lt_iff₀ h.B).mp ht,h.toRoots.right]
  exact h.alone.trans (one (station h.has) hs.ne
    (signed_low ⟨h.oval,hb,h.toRoots.full t⟩ (h.toRoots.poles t).2.1 h.toRoots.sides.2.1 hs.ne))
end Chambers.Fence.Crowd
