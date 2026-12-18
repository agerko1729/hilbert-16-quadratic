import DuplexPortGeneric261

/-! A continuous lower ceiling for the affine coefficient
at which the two stations are unique and the first focal
quantity is positive. -/
open Set
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Two (Bay)
open Ascend (score sheet)
variable {p : Params} {x y : ℝ}

def sqLead (p : Params) := p.q*p.t^2*p.A
def sqMiddle (p : Params) := p.q*p.t^2+(p.A-1)*p.t
def cost (p : Params) := (sqMiddle p)^2/(4*sqLead p)
def need (p : Params) := (p.C+(1+p.q)*p.t^2)*(1-p.A)+p.k*(1+p.A)^2*p.θ/(p.q*p.A-p.k)
def floor (p : Params) := min (p.C-cost p) (need p)-1

theorem station_rule (h : Bay p) (he : p.R p.A=0) (hy : y≠0) :
    p.R y=(p.A-y)*(sqLead p*(1/y)^2+sqMiddle p*(1/y)-p.C*(p.A+y)-p.e) := by
  rw [Params.R,at_null h] at he
  rw [Params.R,p.xNull_eq]
  unfold sqLead sqMiddle
  field_simp
  linear_combination y^2*he

theorem minimum (h : Bay p) (x : ℝ) : 0≤sqLead p*x^2+sqMiddle p*x+cost p := by
  have hd : 0<sqLead p := mul_pos (mul_pos h.q (sq_pos_of_pos h.t)) h.A
  have hv : sqLead p*x^2+sqMiddle p*x+cost p=(2*sqLead p*x+sqMiddle p)^2/(4*sqLead p) := by
    unfold cost;field_simp;ring
  rw [hv];positivity

theorem low_wall (h : Bay p) (he : p.R p.A=0) (hx : p.e≤floor p) : Wall p := by
  have hh : p.e<p.C-cost p := (hx.trans_lt (sub_lt_self _ zero_lt_one)).trans_le (min_le_left _ _)
  have hg (y : ℝ) (hy : -1≤y) (ha : y<p.A) (hn : y≠0) : 0<p.R y := by
    rw [station_rule h he hn]
    have hv := mul_lt_mul_of_neg_left (show -1<p.A+y by linarith only [h.A,hy]) h.C
    exact mul_pos (sub_pos.mpr ha) (by linarith only [minimum h (1/y),hv,hh])
  exact wall h he (fun y hy => hg y hy.1 (hy.2.trans h.A) hy.2.ne)
    (fun y hy => hg y (by linarith only [hy.1]) hy.2 hy.1.ne')

theorem low_score (h : Wall p) (ht : p.k<p.q*p.A) (hx : p.e≤floor p) : 0<score p := by
  have hh : p.e<need p := (hx.trans_lt (sub_lt_self _ zero_lt_one)).trans_le (min_le_right _ _)
  have hv := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hh)
  have he := sheet_score (e:=p.e) h.bay h.bay.A
  rw [h.focus.sheet_eq] at he
  unfold need at hv
  rw [mul_sub,mul_add,mul_div_cancel₀ _ (sub_pos.mpr ht).ne'] at hv
  rw [he];linarith only [hv]

def deep (p : Params) (e : ℝ) := sheet p (p.A,min e (floor p))
theorem low (h : Bay p) (ht : p.k<p.q*p.A) (e : ℝ) :
    Wall (deep p e) ∧ 0<score (deep p e) := by
  have hp : (deep p e).e≤floor (deep p e) := min_le_right _ _
  have hw := low_wall (sheet_bay h h.A) (sheet_root h h.A) hp
  exact ⟨hw,low_score hw ht hp⟩
theorem Wall.deep (h : Wall p) (hv : Ready p) (ht : 0≤score p) (hx : x≤p.e) :
    JoinedIn surface (Two.model p) (Two.model (Port.deep p x)) := by
  have hh := h.fall hv ht (sub_nonneg.mpr ((min_le_left x (floor p)).trans hx))
  simpa only [Port.lower,Port.deep,sub_sub_cancel] using hh
end Chambers.Fence.Port