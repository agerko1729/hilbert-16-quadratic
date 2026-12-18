import SecMotion261

/-! The motion crosses the finite double-zero locus
strictly into the gap. Hence starting in the gap cannot
lead to a finite collision. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
variable (m : Motion)

def quad (s z : ℝ) := m.A s*z^2-m.H s*z+m.B s
def grad (s z : ℝ) := 2*m.A s*z-m.H s
def margin (s : ℝ) := 4*m.A s*m.B s-m.H s^2

theorem value_id (s : ℝ) : 3*m.quad s (m.T s)=(1+m.T s^2)^2*m.speed s := by
  rw [pow_two (1+_),mul_assoc,m.speed_id]
  unfold quad H R A B;ring

theorem grad_id (s : ℝ) : 3*m.grad s (m.T s)=
    (1+m.T s^2)*(2*m.T s*m.speed s-3*m.R s) := by
  have he := m.speed_id s
  unfold grad H R A B
  linear_combination -2*m.T s*he

theorem gain_id (s : ℝ) : (1+m.T s^2)*(m.gain s-m.D s/3)=m.grad s (m.T s) := by
  have he := m.grad_id s
  unfold gain R at *
  linear_combination -he/3

theorem margin_diff (s : ℝ) : HasDerivAt m.margin
    (4*(m.A s-2*m.B s)*m.gain s-2*m.H s*m.push s) s := by
  apply ((((m.a_diff s).const_mul 4).mul (m.b_diff s)).sub ((m.h_diff s).pow 2)).congr_deriv
  ring

variable {m} {s : ℝ}

theorem Clear.grad_pos (h : m.Clear s) : 0<m.grad s (m.T s) := by
  have he := m.grad_id s
  have hz : 0<2*m.T s*m.speed s-3*m.R s := by linarith only [h.left,mul_pos h.right h.speed]
  linarith only [he,mul_pos (show 0<1+m.T s^2 by positivity) hz]

theorem Clear.cross (e : m.Clear s) (hz : m.margin s=0) : 0<deriv m.margin s := by
  let q := m.H s/(2*m.A s)
  have ha := e.positive
  have hq : 0<q := div_pos e.height_pos (mul_pos two_pos ha)
  have he : m.H s = 2*m.A s*q := (mul_div_cancel₀ _ (mul_pos two_pos ha).ne').symm
  have hb : m.B s=m.A s*q^2 := by
    unfold margin at hz
    rw [he] at hz
    apply mul_left_cancel₀ ha.ne'
    linear_combination hz/4
  let v := m.T s-q
  have hgrad : m.grad s (m.T s)=2*m.A s*v := by rw [grad,he];unfold v;ring
  have hv : 0<v := pos_of_mul_pos_right (hgrad.symm ▸ e.grad_pos) (mul_pos two_pos ha).le
  have hqu : m.quad s (m.T s)=m.A s*v^2 := by rw [quad,he,hb];unfold v;ring
  have h₁ := m.gain_id s
  have h₂ := m.value_id s
  rw [hgrad] at h₁
  rw [hqu] at h₂
  have h₃ : 3*v*m.gain s=2*(1+m.T s^2)*m.speed s+v*m.D s := by
    apply mul_left_cancel₀ (show 1+m.T s^2≠0 by positivity)
    linear_combination 3*v*h₁+2*h₂
  have h₄ : (1+m.T s^2)*m.speed s<3*v*m.gain s := by
    linarith only [h₃,mul_pos hv e.trace,mul_pos (show 0<1+m.T s^2 by positivity) e.speed]
  have h₅ : 0<(1+q^2)*m.gain s+q*(3*v*m.gain s-(1+m.T s^2)*m.speed s) :=
    add_pos (mul_pos (by positivity) e.gain_pos) (mul_pos hq (sub_pos.mpr h₄))
  rw [(m.margin_diff s).deriv,he,hb,push]
  unfold v at h₅
  linarith only [mul_pos ha h₅]

theorem interval_gap (h : Gap (m.A 0) (m.B 0) (m.H 0)) (hl : ∀ t∈Icc 0 s, m.Clear t)
    (hs : 0≤s) : Gap (m.A s) (m.B s) (m.H s) := by
  refine ⟨(hl _ ⟨hs,le_rfl⟩).positive,sub_pos.mp ?_⟩
  change 0<m.margin s
  rcases hs.eq_or_lt with rfl|hs
  · exact sub_pos.mpr h.2
  exact FourCycles.Excursion.upcross hs (fun _ _ => (m.margin_diff _).differentiableAt)
    (fun t ht => (hl _ ht).cross) (sub_pos.mpr h.2).le

theorem transit {a b h d r t : ℝ} (w : Wall a b h d r t) :
    let m := make a b d t
    ∃ c, 0<c ∧ 0<ell (m.A c) (m.B c) (m.H c) (m.D c) ∧
      ∀ s∈Icc 0 c, m.Clear s ∧ Wall (m.A s) (m.B s) (m.H s) (m.D s) (m.R s) (m.T s) := by
  let m := make a b d t
  obtain ⟨c,hc,hr,hh⟩ := ends w
  have h₀ := start w
  have hz : Gap (m.A 0) (m.B 0) (m.H 0) := by rw [h₀.1,h₀.2.1,h₀.2.2.1];exact w.gap
  have hg (s) (hs : s∈Icc 0 c) := interval_gap hz (fun t ht => (hh t ⟨ht.1,ht.2.trans hs.2⟩).1) hs.1
  have he : 0<ell (m.A c) (m.B c) (m.H c) (m.D c) := by
    have ht : m.H c=m.D c := by rw [H,hr,zero_mul,sub_zero]
    have hd := (hh _ ⟨hc.le,le_rfl⟩).1.trace
    have hp := (hg _ ⟨hc.le,le_rfl⟩).bpos
    rw [ht];unfold ell
    linarith only [hd,mul_pos hp hd]
  have hp : Continuous (fun s => ell (m.A s) (m.B s) (m.H s) (m.D s)) := by
    have hA := m.cA;have hB := m.cB;have hH := m.cH;have hD := m.cD
    unfold ell;fun_prop
  obtain ⟨u,hu,hs,he⟩ := ((eventually_mem_nhdsWithin (s:=Iio c)).and
    (((eventually_gt_nhds hc).and (hp.continuousAt.eventually_const_lt he)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨u,hs,he,fun t ht => ?_⟩
  have htt : t<c := ht.2.trans_lt hu
  obtain ⟨h,hR⟩ := hh t ⟨ht.1,htt.le⟩
  obtain ⟨hv,hA,hB⟩ := m.invariants t
  exact ⟨h,hg _ ⟨ht.1,htt.le⟩,h.trace,hR htt,h.right,hv,hA,hB⟩

end Chambers.SecWeak.Contact.Motion
