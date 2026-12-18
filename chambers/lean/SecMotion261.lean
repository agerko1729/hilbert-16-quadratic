import SecWall261

/-! Positive speed of the moving saddle parameter up to
the point at which the negative root reaches zero. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact
variable {a b h d r t s : ℝ}

theorem start (w : Wall a b h d r t) :
    let m := make a b d t
    m.A 0=a ∧ m.B 0=b ∧ m.H 0=h ∧ m.D 0=d ∧ m.R 0=r ∧ m.T 0=t := by
  let m := make a b d t
  have ht : m.T 0=t := sub_zero _
  have hd : m.D 0=d := by
    unfold Motion.D Motion.root
    rw [ht]
    change (d+(a+2*b-1)*t)/Real.sqrt (1+t^2)*Real.sqrt (1+t^2)-(a+2*b-1)*t=d
    rw [div_mul_cancel₀ _ (by positivity)];ring
  have hr : m.R 0=r := by rw [Motion.R,hd,ht];linarith only [w.sum]
  have hb : m.B 0=b := by
    rw [Motion.B,hd,ht]
    change (a+2*b-1+2*d*t-3*t^2)/3=b
    rw [w.sum];linarith only [w.mid]
  have ha : m.A 0=a := by rw [Motion.A,hb];change 1+(a+2*b-1)-2*b=a;ring
  exact ⟨ha,hb,by rw [Motion.H,hr,ht,hd];linarith only [w.value],hd,hr,ht⟩

namespace Motion
variable (m : Motion)
theorem cA : Continuous m.A := continuous_iff_continuousAt.mpr fun s => (m.a_diff s).continuousAt
theorem cB : Continuous m.B := continuous_iff_continuousAt.mpr fun s => (m.b_diff s).continuousAt
theorem cD : Continuous m.D := continuous_iff_continuousAt.mpr fun s => (m.d_diff s).continuousAt
theorem cH : Continuous m.H := continuous_iff_continuousAt.mpr fun s => (m.h_diff s).continuousAt
theorem cR : Continuous m.R := continuous_iff_continuousAt.mpr fun s => (m.r_diff s).continuousAt

theorem speed_inc (hL : 0<m.L) : StrictMono m.speed := by
  apply strictMono_of_deriv_pos
  intro s
  have he := ((m.t_diff s).div (m.root_diff s) (m.root_pos s).ne').const_mul m.L
  have hd : HasDerivAt m.speed (m.L/m.root s^3) s := by
    apply (he.const_sub m.K).congr_deriv
    field_simp [(m.root_pos s).ne']
    nlinarith only [m.root_sq s]
  rw [hd.deriv];exact div_pos hL (pow_pos (m.root_pos s) 3)

structure Clear (s : ℝ) : Prop where
  speed : 0<m.speed s
  trace : 0<m.D s
  left : m.R s≤0
  right : 0<m.T s

variable {m}

theorem Clear.positive (e : m.Clear s) : 0<m.A s := by
  have he := m.speed_id s
  have hi : 3*(m.A s+m.R s*m.T s-1)=m.K-m.D s*m.T s := by unfold A R B;ring
  linarith only [he,hi,mul_pos (by positivity : 0<1+m.T s^2) e.speed,
    mul_nonpos_of_nonpos_of_nonneg e.left e.right.le]

theorem Clear.gain_pos (e : m.Clear s) : 0<m.gain s := by
  unfold gain
  linarith only [mul_pos e.speed e.right,(m.invariants s).1,e.left,e.right]

theorem Clear.height_pos (e : m.Clear s) : 0<m.H s := by
  unfold H
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg e.left (sq_nonneg _)).trans_lt e.trace)

theorem ends (w : Wall a b h d r t) :
    let m := make a b d t
    ∃ c, 0<c ∧ m.R c=0 ∧ ∀ s∈Icc 0 c, m.Clear s ∧ (s<c → m.R s<0) := by
  let m := make a b d t
  have e := start w
  have hk : 0<m.K := (mul_pos w.dpos w.pos).trans (sub_pos.mp w.cap)
  have hL : 0<m.L := div_pos (add_pos w.dpos (mul_pos hk w.pos)) (Real.sqrt_pos.mpr (by positivity))
  have hspeed : 0<m.speed 0 := by
    have he := m.speed_id 0
    rw [e.2.2.2.1,e.2.2.2.2.2] at he
    exact pos_of_mul_pos_right (he.symm ▸ w.cap) (by positivity)
  have hp {s : ℝ} (hs : 0≤s) : 0<m.speed s := hspeed.trans_le ((m.speed_inc hL).monotone hs)
  have hm : StrictMonoOn m.D (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) m.cD.continuousOn
    intro s hs;rw [(m.d_diff s).deriv];exact hp (interior_subset hs)
  have hr : StrictMonoOn m.R (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) m.cR.continuousOn
    intro s hs;rw [(m.r_diff s).deriv];exact add_pos (hp (interior_subset hs)) two_pos
  have hv {s : ℝ} (hs : 0≤s) : 0<m.D s :=
    (e.2.2.2.1.symm ▸ w.dpos).trans_le (hm.monotoneOn (mem_Ici.mpr le_rfl) hs hs)
  have ht : 0<m.R t := by rw [R,show m.T t=0 from sub_self _,mul_zero,sub_zero];exact hv w.pos.le
  have hz : m.R 0<0 := e.2.2.2.2.1.trans_lt w.neg
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc w.pos.le m.cR.continuousOn ⟨hz.le,ht.le⟩
  have h₀ : 0<c := hc.1.lt_of_ne (by rintro rfl;exact hz.ne he)
  have h₁ : c<t := hc.2.lt_of_ne (by rintro rfl;exact ht.ne' he)
  refine ⟨c,h₀,he,fun s hs => ?_⟩
  exact ⟨⟨hp hs.1,hv hs.1,(hr.monotoneOn hs.1 hc.1 hs.2).trans_eq he,sub_pos.mpr (hs.2.trans_lt h₁)⟩,
    fun h => (hr hs.1 hc.1 h).trans_eq he⟩

end Motion
end Chambers.SecWeak.Contact
