import AscendBasinOrdinary261
import AscendWeakBound261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Shelf (grade red rate)
open ChamberWeakBound (X label)
def qsign (p : Params) := p.q*p.A-p.k
def tag (p : Params) := (red p p.A p.e)^2*(1+p.A)/(X p)^3

theorem exchange (h : Mark p) : red p p.A p.e=p.β := by
  unfold red
  rw [p.interpolate_e h.range.1 h.bank.ne',h.pole]
  ring
theorem X_pos (h : Area p) : 0<X p := by
  unfold X
  have hr := h.room
  unfold Shelf.room at hr;linarith only [hr]
theorem value (h : Mark p) : tag p=(label p)^2 := by
  rw [tag,label,exchange h,abs_of_pos (X_pos h.toArea),div_pow,mul_pow,mul_pow,
    Real.sq_sqrt (add_pos zero_lt_one h.toArea.pos).le,Real.sq_sqrt (X_pos h.toArea).le]
  ring

theorem grade_eq (h : Mark p) : grade p = (qsign p)*p.β+p.k*(1+p.A)^2*p.θ := h.grade
theorem grade_pos (h : Mark p) : 0<grade p ↔ 0<Hopf.first (model p) (vertex p) := by
  rw [h.grade,←mul_pos_iff_of_pos_left h.range.1,←h.first,mul_pos_iff_of_pos_left (pow_pos h.freq_pos _)]

def press (p : Params) (i : ℝ) := grade p/((1+p.A)*(p.A+i))
def wind (p : Params) (i : ℝ) : Base := (-p.direction.A, -p.direction.e+press p i,-Shelf.rate p-p.A*press p i)

theorem rate_eq (h : Mark p) :
    Shelf.rate p= -(2*p.C*p.A+p.e)*p.direction.A-p.A*p.direction.e := by
  have ha := h.toArea.pos
  have hq := h.bank
  have hk := h.k_pos
  have hs : 1-p.q≠0 := hk.ne'
  simp only [Shelf.rate,grade,Shelf.power,red,Bautin.Sky.Press.V,Params.direction,FourCycles.Variation.b₀,
    FourCycles.Variation.lam,←h.ceiling,Ascend.ceiling,Params.t,Params.θ,Params.k]
  field_simp;ring

theorem red_rate (h : Mark p) :
    -(p.C+(1+p.q)*p.t^2)*p.direction.A-p.direction.e= -p.k*p.θ-p.β/(1+p.A) := by
  have ha := h.toArea.pos
  have hq := h.bank
  have hk : 1-p.q≠0 := h.k_pos.ne'
  rw [←exchange h]
  unfold red Params.direction Params.θ Params.k Params.t
  field_simp;ring

theorem wind_A (p : Params) (i : ℝ) : (wind p i).1=X p/(1+p.A) := by
  unfold wind X; rw [Shelf.step];unfold Shelf.room;ring

def drift (p : Params) (i : ℝ) := (1+p.k+p.k*p.A)*p.β/(1+p.A)^2-(1-i)*press p i/(1+p.A)
theorem drift_eq (h : Mark p) {i : ℝ} (hi : 0 ≤ i) :
    -(p.C+(1+p.q)*p.t^2)*(wind p i).1-(wind p i).2.1=drift p i := by
  rw [show -(p.C+(1+p.q)*p.t^2)*(wind p i).1-(wind p i).2.1=
    -(-(p.C+(1+p.q)*p.t^2)*p.direction.A-p.direction.e)-press p i by unfold wind;ring,red_rate h]
  have ha := h.toArea.pos
  unfold drift press
  rw [grade_eq h]
  field_simp
  unfold qsign Params.k;ring

def surge (p : Params) (i : ℝ) :=
  (2*X p*grade p+p.β*(Focused.strength p-5)-(qsign p)*grade p*(1-i)/(p.A+i))/(1+p.A)^2
theorem surge_eq (h : Mark p) {i : ℝ} (hi : 0 ≤ i) :
    (p.q*p.β+2*p.k*(1+p.A)*p.θ)*(wind p i).1+(qsign p)*drift p i=surge p i := by
  have ha := h.toArea.pos
  rw [wind_A]
  unfold surge drift press
  rw [grade_eq h]
  field_simp
  unfold X qsign Focused.strength Params.k;ring

theorem lift_surge (h : Mark p) {i : ℝ} (hi : i∈Icc (0:ℝ) 1) (hg : 0<grade p) : 0<surge p i := by
  have hx := X_pos h.toArea
  have hb := h.theta.trans h.toArea.back
  have hn : 0<p.A+i := add_pos_of_pos_of_nonneg h.toArea.pos hi.1
  have ht : qsign p<2*X p := by
    have ha := mul_lt_mul_of_pos_left h.toArea.large (show 0<2-3*p.q by linarith only [h.high])
    unfold qsign X Params.k;linarith only [ha,h.high]
  have hr := mul_pos (show 0<2*X p by positivity) hg
  have he : qsign p*grade p*(1-i)/(p.A+i)<2*X p*grade p := by
    rw [div_lt_iff₀ hn]
    exact (mul_le_mul_of_nonneg_right (mul_lt_mul_of_pos_right ht hg).le (sub_nonneg.mpr hi.2)).trans_lt
      (mul_lt_mul_of_pos_left (by linarith only [h.toArea.large,hi.1]) hr)
  exact div_pos (by linarith only [he,mul_nonneg hb.le (sub_nonneg.mpr h.strength)])
    (sq_pos_of_pos (add_pos zero_lt_one h.toArea.pos))

end Chambers.Ascend.Basin.Vale
