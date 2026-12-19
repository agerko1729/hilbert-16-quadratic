import SkiesBirchFrame261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Lift
variable {f g:Coeff} {q:Plane} {s:ℝ}
private def speedNet (N:Network f) (hs:0<s):Network (s • f) where
  knots:=N.knots
  inhabit:=N.inhabit
  go a ha b hb:=Relation.TransGen.mono (fun _ _ h=>⟨h.1,h.2.1,scale_edge hs h.2.2⟩) _ _ (N.go a ha b hb)
private theorem timeSub (N:Network f) (M:Network g) (hk:N.knots=M.knots) (hs:0<s) (he:g=s • f):N.support⊆M.support:=by
  subst g
  rintro _ (h|⟨a,b,z,e,t,rfl⟩)
  · exact M.knot_mem (hk ▸ h)
  have hh:M.Track a b (fun u=>z (s*u)):=⟨⟨e.orbit.clock hs.ne' (positive_clock s),
    e.start.comp (tendsto_id.const_mul_atBot hs),e.stop.comp (tendsto_id.const_mul_atTop hs)⟩,hk ▸ e.left,hk ▸ e.right⟩
  simpa [mul_div_cancel₀ _ hs.ne'] using M.track_mem hh (t/s)
private theorem Control.speed (hc:Control (s • f) q) (hs:0<s):Control f q:=by
  intro N
  let T:=speedNet N hs
  have hk:T.support=N.support:=Subset.antisymm
    (timeSub T N rfl (inv_pos.mpr hs) (inv_smul_smul₀ hs.ne' f).symm) (timeSub N T rfl hs rfl)
  obtain ⟨h,hz⟩:=hc T
  refine ⟨⟨(TraceWall.origin_scale hs.ne').mp h.zero,?_,?_,?_⟩,hz⟩
  · have ha:=h.focus
    rw [smul_tr,smul_det,mul_pow,mul_left_comm] at ha
    exact lt_of_mul_lt_mul_left ha (sq_nonneg _)
  · unfold Network.Uncut Network.Sided;rw [←hk];exact h.uncut
  intro a ha hd hn
  unfold Network.Sided;rw [←hk]
  exact h.others a ((TraceWall.origin_scale hs.ne').mpr ha) (by rw [smul_det];positivity) hn
theorem Control.stretch (hc:Control f q) (hs:s≠0):Control (s • f) q:=by
  have hp (c:ℝ) (he:0<c):Control (c • f) q:=Control.speed (by rwa [inv_smul_smul₀ he.ne']) (inv_pos.mpr he)
  rcases hs.lt_or_gt with h|h
  · exact Control.unrev (neg_smul s f ▸ hp _ (neg_pos.mpr h))
  exact hp _ h
theorem Control.push {M:Matrix2} {u:Plane} (hc:Control f q) (h:Pushes M u f g)
    (hi:¬badInfinity g) (hs:SimpleZeros g) (hg:angularTag g=3):Control g (act M q+u):=by
  apply Control.pull _ h.inverse hi hs hg
  simpa [act_add,inv_act _ _ h.nonsingular,add_assoc] using hc
end Chambers.Skies.Median