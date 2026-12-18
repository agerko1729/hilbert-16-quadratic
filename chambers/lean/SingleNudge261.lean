import SingleBoat261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Well
variable {v : Well} {g : ℝ}
def nudge (v : Well) (s : ℝ) : Well := { v with p := v.p-s*v.g }
theorem initial : v.nudge 0=v := by simp [nudge]
theorem Wide.amount (h : v.Wide) (s : ℝ) : (v.nudge s).A=v.A+2*s := by
  rcases (unit_iff _).mp h.unit with hg|hg <;>simp [nudge,A,hg] <;>ring

theorem Inlet.nudge (h : v.Inlet) (hp : v.A=0) : ∀ᶠ s in 𝓝 (0:ℝ),(v.nudge s).Stream := by
  have ht : v.seed<0 := by have he := h.other;rw [barrier,hp] at he;linarith only [he]
  let W := v.nudge
  have he : W 0=v := initial
  have hc : Continuous (fun s => (W s).p) := by unfold W Well.nudge;fun_prop
  have hs : Continuous (fun s => (W s).seed) := by unfold seed A T W Well.nudge;fun_prop
  have hr : Continuous (fun s => (W s).width) := by unfold width W Well.nudge;fun_prop
  have hb : Continuous (fun s => (W s).barrier) := by unfold barrier seed A T W Well.nudge;fun_prop
  have hw : Continuous (fun s => (W s).score) := by unfold score testScore T A W Well.nudge;dsimp;fun_prop
  have ha (x) : Continuous (fun s => (W s).A*x) := by unfold A W Well.nudge;fun_prop
  filter_upwards [hc.continuousAt.eventually_const_lt (he.symm ▸ h.pos),
    (hs.pow 2).continuousAt.eventually_lt hr.continuousAt (show (W 0).seed^2<(W 0).width by rw [he]; exact h.gap),
    hb.continuousAt.eventually_const_lt (he.symm ▸ h.other),hw.continuousAt.eventually_const_lt (he.symm ▸ h.merit),
    (ha v.a).continuousAt.eventually_lt hs.neg.continuousAt
      (show (W 0).A*v.a < -(W 0).seed by rw [he,hp,zero_mul];exact neg_pos.mpr ht),
    hs.continuousAt.eventually_lt (ha v.c).continuousAt
      (show (W 0).seed < (W 0).A*v.c by rw [he,hp,zero_mul];exact ht)] with s h₁ h₂ h₃ h₄ h₅ h₆
  have hw : (W s).Inlet := ⟨⟨h₁,h.unit,h.right,h.left,h.lower⟩,h₂,h₃,h₄⟩
  exact hw.fails h₅ (.inl h₆)

theorem Inlet.wing (h : v.Inlet) (hp : v.A=0) (hg : |g|=1) :
    ∃ w:Well,w.g=v.g ∧ w.Stream ∧ 0<g*w.A ∧ JoinedIn Twin.Pair.mixed v.boat w.boat := by
  obtain ⟨r,hr,hv⟩ := Metric.eventually_nhds_iff.mp (h.nudge hp)
  let f := fun t:ℝ => t*g*(r/2)
  have hs (t) (ht:t∈unitInterval) : (v.nudge (f t)).Stream := by
    apply hv
    rw [Real.dist_eq,sub_zero]
    unfold f
    rw [abs_mul,abs_mul,hg,mul_one,abs_of_nonneg ht.1,abs_of_pos (half_pos hr)]
    exact (mul_le_of_le_one_left (half_pos hr).le ht.2).trans_lt (half_lt_self hr)
  have hw := afloat (V:=fun t => v.nudge (f t))
    (fun t _ => ⟨by unfold Well.nudge f;fun_prop,continuousAt_const,continuousAt_const,continuousAt_const,continuousAt_const⟩) hs
  have h₀ : f 0=0 := by simp [f]
  rw [h₀,initial] at hw
  refine ⟨v.nudge (f 1),rfl,hs 1 (by norm_num),?_,hw⟩
  rw [h.toWide.amount,hp,zero_add]
  rcases (unit_iff _).mp hg with hg|hg <;> unfold f <;> rw [hg] <;> linarith only [hr]

def central (g:ℝ) : Well := ⟨1/2,2,1,2+g/2,g⟩
theorem center (hg : |g|=1) : (central g).Inlet ∧ (central g).A=0 := by
  rcases (unit_iff _).mp hg with rfl|rfl <;>
    refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_⟩ <;> norm_num [central,A,T,barrier,seed,width,score,testScore]
end Chambers.Flank.Well