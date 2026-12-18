import CrowdOpposite261

/-! The finite-zero obstruction to a noncontracting
strong orbit when the damping roots have opposite signs. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open FourCycles (Params ReturnAt Surrounds upperHalfPlane)
open FourCycles.One.Stable (StraightRise Drive)
open Two (Bay Below asRaw model)
open Port (lift eval_lift)
variable {p : Params} {m : Plane} {b : FourCycles.Positive.Profile}
variable {G : Set Plane} {P : ℝ → ℝ} {x : ℝ}

theorem sink (h : Bay p) (hb : FourCycles.Positive.Represents p b)
    (hd : b.d<0) (hs : 1<b.S) (s : FourCycles.Saddle.Flights p) : Port.Route p b := by
  have hl := below_sink h hb hd hs s
  have hr : p.R p.A<0 := by
    rw [(Two.levels hb).1]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos hd) (add_pos h.A b.S_pos)
  have hα : 0<p.α := div_pos (neg_pos.mpr hr) (add_pos zero_lt_one h.A)
  have hβ : 0<p.β := div_pos (hl _ ⟨le_rfl,by norm_num⟩) (add_pos zero_lt_one h.A)
  have ht : p.θ<0 := neg_pos.mp (hb.u_eq ▸ b.u_pos)
  have hh : StraightRise p (lift p) := by
    refine ⟨h.range,h.q,h.k,fun y _ => (eval_lift p y).symm ▸ neg_pos.mpr hr,rfl,?_,
      neg_pos.mpr hr,ht,hα,hβ,?_,?_⟩
    · rw [hb.correction_eq,zero_sub,zero_add]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (neg_neg_of_pos b.ρ_pos)) b.S_pos
    · simp [lift,Drive.eval,hr.le]
    rw [Drive.shifted_α,eval_lift]
    simp [Params.α]
  exact ⟨hh,h,hl,hb,hd,⟨s⟩⟩

theorem single (h : Bay p) (he : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m≠0)
    (hs : Surrounds G m) (hv : ReturnAt p.field G P x) (hn : 1≤deriv P x) :
    ∃n,Ends (asRaw p) m n := by
  open FourCycles in
  have hg := (Tests.sides h.range he hy hv.1 hs).1
  obtain ⟨b,hb,hs'⟩ := ChamberInputs.positive_one_profile h.range h.q h.k h.gap hg hv hn
  have hu : 1<b.cutoff := by
    unfold Positive.Profile.cutoff
    linarith only [div_pos (show 0<b.k from sub_pos.mpr b.q_lt) b.q_pos]
  have hS : 1<b.S := by nlinarith only [hs',hu]
  have hc := Ascend.strong_orbit hv.1 he (Confinement.horiz p) ht hs
  have hshift := hb.shift_eq
  have ha := add_pos zero_lt_one h.A
  have hA := add_pos h.A b.S_pos
  rcases Params.sign_of_upper_mark h.range hy ⟨_,hc⟩ with ⟨_,hi⟩|⟨hi,_⟩|⟨hi,hj⟩
  · have hpos := mul_pos ha hi
    rw [hshift] at hpos
    have hd := neg_of_mul_pos_right (pos_of_mul_pos_left hpos hA.le) (neg_nonpos.mpr b.u_pos.le)
    obtain ⟨L,_,u,_⟩ := Saddle.flights_of_return h.range hg hv
    obtain ⟨a,ha⟩ := (sink h hb hd hS (u.paired h.range)).strong (left_mem_Ico.mpr zero_lt_one)
    rw [Port.starts] at ha
    rw [ha.only m he hy]
    obtain ⟨n,hh,_⟩ := ha.ends
    exact ⟨_,hh⟩
  · exact (ht hi).elim
  have hx : 0<p.R p.A := neg_neg_iff_pos.mp ((div_neg_iff.mp hj).resolve_left (fun hh => ha.not_gt hh.2)).1
  obtain ⟨b,hb,hd,hd'⟩ := Two.necessary h.range h.q h.k h.gap hx hg hv hn
  have hh := Ascend.Box.of_domain hb hd hd'
  rw [Params.mark_trace h.range hy he,Params.h,div_pos_iff_of_pos_right hy] at hi
  have hm := (sub_pos.mp (pos_of_mul_pos_left hi (add_pos zero_lt_one hy).le)).le
  have hshort : Ascend.Short p := fun _ hy => hh.projection hg hv hn he hm hs hy
  obtain ⟨n,hp,_⟩ := h.ends (fun _ hy => hh.opposite hy) he hy (hh.cap_zero h.ascend hshort.soft he hm).2
    (fun z hz hy => (hh.split_zero h.ascend hshort he hm hz).resolve_left hy.not_gt)
  exact ⟨_,hp⟩
end Chambers.Fence.Crowd