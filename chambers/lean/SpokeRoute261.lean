import SpokeSide261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {e x : ℝ} {K : Set Plane}

private theorem one_sq' : (1:ℝ)^2=1 := by norm_num

theorem RailData.west (h : a.RailData) (hk : (field (a.atMark 1 e)).PeriodicOrbit K)
    (hx : 0≤x) (hp : peg x∈K) :
    FourCycles.Surrounds K 0 ∧ tr (a.atMark 1 e) 0 ^ 2 < 4*det (a.atMark 1 e) 0 := by
  have hc := a.frame one_sq' e
  obtain ⟨p,⟨hz,hd⟩,hs,_⟩ := FourCycles.periodic_orbit_mark hk
  rw [field_eval] at hz
  rw [field_trace,field_det] at hd
  obtain ⟨q,hq⟩ := surj_frame hc p
  rw [hq] at hz
  have ha := (frame_zeros hc q).mp hz
  have hb : 0<det (a.form e) q := by
    rw [←(hc.eigenvalues _).2,←hq]
    linarith only [hd,sq_nonneg (tr (a.atMark 1 e) p)]
  rcases h.marks ha hb with rfl|rfl
  · rw [base one_sq'] at hq
    rw [hq] at hs hd
    exact ⟨hs,hd⟩
  let J := hc.inverse.conjugacy
  have hid (s : Plane) : J.map (act (reflect 1) s+(-1,0))=s := by
    change act (inv (reflect 1)) _ + _ = _
    rw [act_add,inv_act _ _ hc.nonsingular]
    simp
  have ho := FourCycles.Conjugacy.surrounds_map J.map hs
  rw [hq,hid] at ho
  have hg := h.side (by norm_num : (-1:ℝ)^2=1) (J.periodic hk) ho (mem_image_of_mem J.map hp)
  rw [show peg x=act (reflect 1) (x+1,0)+(-1,0) by simp [act,peg,reflect],hid] at hg
  have hv := a.width h.good one_sq'
  dsimp at hg
  linarith only [hx,hv,hg]

def disc (a : Pair) := 2*a.g*a.v*(1-a.ρ)
def cap (a : Pair) := Real.sqrt (4*a.disc)
def turn (a : Pair) (t : ℝ) := a.atMark 1 (t-a.β)

theorem axis_trace (a : Pair) (t : ℝ) : tr (a.form (t-a.β)) (1,0)=t := by simp [a.rate]
theorem axis_index (a : Pair) (t : ℝ) : det (a.form t) (1,0)=a.disc := by simp [a.index,disc]
theorem turn_trace (a : Pair) (t : ℝ) : tr (a.turn t) 0=t := (mark_trace one_sq' _).trans (a.axis_trace t)
theorem turn_index (a : Pair) (t : ℝ) : det (a.turn t) 0=a.disc := by
  rw [turn,←base one_sq',((a.frame one_sq' _).eigenvalues _).2,a.axis_index]
theorem RailData.index_pos (h : a.RailData) : 0<a.disc := by
  rw [←a.axis_index 0]; exact a.regular_axis h.good one_sq'
theorem RailData.squared (h : a.RailData) : a.cap^2=4*a.disc :=
  Real.sq_sqrt (mul_nonneg (by norm_num) h.index_pos.le)

theorem RailData.turn_up (h : a.RailData) (t x : ℝ) (hx : 0<x) : 0<spin (a.turn t) (peg x) := by
  rw [spin,turn,a.spec one_sq']
  simp [peg,wedge]
  exact mul_pos hx (mul_pos h.good.2.1 (by nlinarith only [hx,sq_nonneg x]))

theorem angle_static (a : Pair) (t e : ℝ) : angularTag (a.form t)=angularTag (a.form e) := by
  simp [angularTag,form]

theorem RailData.turn_good (h : a.RailData) (t : ℝ) :
    SimpleZeros (a.turn t) ∧ ¬badInfinity (a.turn t) ∧ leadingTag (a.turn t)=0 ∧
      angularTag (a.turn t)=angularTag (a.form 0) := by
  have hc := a.frame one_sq' (t-a.β)
  obtain ⟨hi,hl⟩ := h.inf (t-a.β)
  obtain ⟨hu,hv⟩ := Node.Elliptic.direct_tags hc hi (by rw [direct]; exact zero_lt_one)
  exact ⟨simple_push hc (h.simple _),Frames.transport hc hi,hu.symm.trans hl,hv.symm.trans (a.angle_static _ _)⟩

def RailData.route (h : a.RailData) (h₁ : angularTag (a.form 0)=1) : Spoke.Route where
  F := a.turn
  top := a.cap
  cont := change_cont continuous_const continuous_const (a.cont.comp (continuous_id.sub continuous_const))
    (by intro t;rw [direct];exact one_ne_zero)
  simple t _ := (h.turn_good t).1
  center t _ := (a.turn_index t).symm ▸ h.index_pos
  rotor t ht := by
    apply rotates h.good one_sq' le_rfl
    · rw [a.axis_trace];exact ht.1.le
    rw [a.axis_trace,a.axis_index,←h.squared]
    exact pow_lt_pow_left₀ ht.2 ht.1.le (by decide)
  trace t ht := (a.turn_trace t).symm ▸ ht.1
  good t _ := (h.turn_good t).2.1
  lead t _ := (h.turn_good t).2.2.1
  one t _ := (h.turn_good t).2.2.2.trans h₁
  up t _ := h.turn_up t
  polar t _ _ hk _ hx hp := (h.west hk hx.le hp).1
  rail t _ := ⟨a.rail h.good h.skew one_sq' _⟩
  shift t _ s _ := by
    simpa only [turn,sub_sub_sub_cancel_right] using a.mark_shift one_sq' (s-a.β) (t-a.β)
end Chambers.Twin.Pair