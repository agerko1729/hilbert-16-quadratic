import DuplexPort261
import AscendSheet261

/-! No hidden zeros can appear on increasing the constant
to the zero-trace wall from a paired sink. -/
open Set
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open FourCycles.One.Stable (Drive StraightRise Conditions)
open Two (Bay model spec Below asRaw)
open Ascend (Focused vertex)
variable {p : Params} {m : Plane} {t : ℝ}

def lift (p : Params) : Drive := ⟨0,0,-p.R p.A⟩
def go (p : Params) := (lift p).shift p
def endAt (p : Params) := go p 1
@[simp] theorem starts (p : Params) : go p 0=p := Drive.zero _ _
theorem eval_lift (p : Params) (x : ℝ) : (lift p).eval x= -p.R p.A := by simp [Drive.eval,lift]
theorem goes (p : Params) (t : ℝ) : go p t=Two.rise p (p.j-t*p.R p.A) := by simp [go,lift,Drive.shift,Two.rise,sub_eq_add_neg]
theorem smooth (p : Params) : Continuous (fun t => model (go p t)) := by
  simp only [goes];exact (Two.rising p).comp (by fun_prop)
theorem terminal (h : Bay p) : endAt p=Ascend.sheet p (p.A,p.e) := by
  rw [endAt,goes,one_mul,Ascend.height_eq h.range]
  simp only [Ascend.height,Ascend.base,sub_sub_cancel]
  rfl
theorem below_go (h : Below p) (hr : p.R p.A≤0) (ht : 0≤t) : Below (go p t) := by
  intro y hy;rw [go,Drive.shifted_R,eval_lift]
  exact add_pos_of_pos_of_nonneg (h _ hy) (mul_nonneg ht (neg_nonneg.mpr hr))
theorem range_go (h : Bay p) (t : ℝ) : Bay (go p t) := by rw [goes];exact h.rises _

structure Wall (p : Params) : Prop where
  bay : Bay p
  focus : Focused p
  down : Below p
  only : ∀v,p.field.eval v=0 → 0<v.2 → v=vertex p
theorem Wall.ends (h : Wall p) : ∃n,Ends (asRaw p) (vertex p) n ∧ tr (model p) n<0 :=
  h.bay.ends h.down h.focus.zero h.bay.A h.focus.positive h.only

structure Route (p : Params) (b : FourCycles.Positive.Profile) : Prop extends StraightRise p (lift p) where
  bay : Bay p
  down : Below p
  profile0 : FourCycles.Positive.Represents p b
  sink : b.d<0
  flight : Nonempty (FourCycles.Saddle.Flights p)

theorem route (h : Strong p m) (v : Pair p m) : ∃b,Route p b := by
  open FourCycles in
  obtain ⟨b,hb,hd,hs⟩ := v.domain h.toBay h.trace
  have hr : p.R p.A<0 := by
    rw [(Two.levels hb).1]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos hd) (add_pos h.A b.S_pos)
  have hα : 0<p.α := div_pos (neg_pos.mpr hr) (add_pos zero_lt_one h.A)
  have hβ : 0<p.β := div_pos (h.down _ ⟨le_rfl,by norm_num⟩) (add_pos zero_lt_one h.A)
  have ht : p.θ<0 := neg_pos.mp (hb.u_eq ▸ b.u_pos)
  have hh : StraightRise p (lift p) := by
    refine ⟨h.toBay.range,h.q,h.k,fun y _ => (eval_lift p y).symm ▸ neg_pos.mpr hr,rfl,?_,
      neg_pos.mpr hr,ht,hα,hβ,?_,?_⟩
    · rw [hb.correction_eq,zero_sub,zero_add]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (neg_neg_of_pos b.ρ_pos)) b.S_pos
    · simp [lift,Drive.eval,hr.le]
    rw [Drive.shifted_α,eval_lift]
    simp [Params.α]
  exact ⟨b,hh,h.toBay,h.down,hb,hd,⟨v.left.flights h.toBay.range⟩⟩

variable {b : FourCycles.Positive.Profile} (h : Route p b)
include h
theorem Route.front : p.R p.A<0 := neg_pos.mp h.const

theorem Route.station (ht : t∈Icc 0 1) :
    ∃ m, (go p t).field.eval m=0 ∧ 0<m.2 ∧ 0<(go p t).field.det m ∧ (go p t).field.trace m≤0 ∧
      ∀v,(go p t).field.eval v=0 → 0<v.2 → v=m := by
  obtain ⟨s⟩ := h.flight
  have hc := Conditions.of_match h.profile0 h.sink s
  have hr := range_go h.bay t
  obtain ⟨m,he,hm⟩ := hr.exists_upper
  have hh := h.toStraightRise.mark_bounds h.profile0 s hc ht hm.le he
  exact ⟨m,he,hm,hh.2.1,hh.2.2,fun v hv hy =>
    h.toStraightRise.marks_equal h.profile0 s hc ht hy.le hm.le hv he⟩

theorem Route.strong (ht : t∈Ico 0 1) : ∃m,Strong (go p t) m := by
  obtain ⟨m,he,hm,hd,hc,hu⟩ := h.station (Ico_subset_Icc_self ht)
  have hr := range_go h.bay t
  exact ⟨m,hr,below_go h.down h.front.le ht.1,he,hm,hd,hc.lt_of_ne (fun hv =>
    (h.toStraightRise.alpha ht.2).ne' (Ascend.vertex_eq hr.ascend he hm hv).2),hu⟩

theorem Route.wall : Wall (endAt p) := by
  have hr := range_go h.bay 1
  obtain ⟨m,he,hm,hd,hc,hu⟩ := h.station (right_mem_Icc.mpr zero_le_one)
  have hh : (go p 1).R (go p 1).A=0 := by rw [go,Drive.shifted_A,Drive.shifted_R,eval_lift];ring
  have hv : (go p 1).field.eval ((go p 1).xNull (go p 1).A,(go p 1).A)=0 := by
    rw [Params.field_nullcline _ hr.A.ne',hh];rfl
  have hz : (go p 1).field.trace m=0 := by
    rw [←hu _ hv hr.A,Params.trace_nullcline _ hr.A.ne' hr.range.2.2.2]
    simp [Params.h]
  rw [(Ascend.vertex_eq hr.ascend he hm hz).1] at hd hu
  have ht : (go p 1).θ<0 := by rw [go,Drive.shifted_θ,h.quad,mul_zero,add_zero];exact h.scale
  exact ⟨hr,⟨⟨hr.range,h.q,h.k,h.joined,ht,h.amplitude.trans_le (h.toStraightRise.beta zero_le_one)⟩,hd⟩,
    below_go h.down h.front.le zero_le_one,hu⟩
end Chambers.Fence.Port