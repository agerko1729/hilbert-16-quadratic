import AscendRimPress261
import AscendRimClose261
import AscendValeBroad261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open FourCycles.Variation (lam b₀ κ)
open Ascend (Base)
open Pull (Rm Ry RV QV Qy Q_D R_D)
variable {p : Params} (u : Flight p) {y : ℝ}


open Ascend.Basin (Area)
def stroke (p : Params) (d : Base) := d.1/(V p).1
def bill (p : Params) (d : Base) := |stroke p d*κ p|/off p
def Gains (p : Params) (d : Base) :=
  stroke p d*(V p).2.1+bill p d<d.2.1 ∧ stroke p d*(V p).2.2+bill p d<d.2.2

theorem stem (h : Area p) : (V p).1<0 := by
  have ha := h.pos
  apply div_neg_of_neg_of_pos _ (by positivity)
  exact neg_neg_of_pos (Ascend.Basin.Vale.X_pos h)
theorem top_off (h : Area p) : 0<off p := div_pos (by linarith only [h.large]) h.bank
theorem first_pos (h : Area p) (hc : p.C<0) : 0<u.firstValue := by
  have ha := h.pos
  have ht := h.bank
  have hq := u.good.positive
  have he : p.j+(1-p.A)*off p+p.q*(off p)^2-dip p=
      p.A*(p.β-p.C+p.q^2*p.t^2/(1+p.q))-p.α := by
    rw [p.interpolate_j ha ht.ne',p.interpolate_e ha ht.ne']
    unfold off dip g Params.t
    field_simp;ring
  unfold Flight.firstValue
  have hg := u.good.force
  rw [he]
  apply div_pos _ (by unfold dip;positivity)
  have hh : 0≤p.A*(p.q^2*p.t^2/(1+p.q)) := by positivity
  linarith only [h.top hc,mul_pos ha h.theta,mul_neg_of_pos_of_neg ha hc,hh]

theorem speed_bound (h : Area p) (hc : p.C<0) (hy : 0<y) :
    off p*y<Flight.run p (u.tangent y) y := by
  have ht : 0<u.tangent y := by
    rcases le_total u.firstValue (slope u.b) with he|he
    · exact (first_pos u h hc).trans_le (u.tangent_over he hy)
    exact (u.north.shape h.k_pos hc).1.trans_le (u.above_end he hy)
  unfold Flight.run
  linarith only [u.initial_speed,mul_pos ht (sq_pos_of_pos hy)]

theorem payment (h : Area p) (hc : p.C<0) (d : Base) (hy : 0<y) :
    -(bill p d*(1+y)) ≤ stroke p d*levy p (u.tangent y) y := by
  have ho := top_off h
  have hp := u.run_pos hy
  have hh : |stroke p d*levy p (u.tangent y) y|≤bill p d*(1+y) := by
    unfold levy bill
    rw [←mul_div_assoc,abs_div,abs_of_pos hp,←mul_assoc,←mul_assoc,abs_mul,abs_mul,
      abs_of_pos hy,abs_of_pos (add_pos zero_lt_one hy),div_mul_eq_mul_div,div_le_div_iff₀ hp ho]
    linarith only [mul_le_mul_of_nonneg_left (speed_bound u h hc hy).le
      (mul_nonneg (abs_nonneg (stroke p d*κ p)) (add_pos zero_lt_one hy).le)]
  exact (abs_le.mp hh).1

theorem edit_rate (h : Area p) (d : Base) (hy : 0<y) :
    let m:=u.tangent y
    let n:=u.ratioTerm y
    let a:=stroke p d
    RV p d m y+(a*shape p m y)*(Rm p m y-n*y^2)-n*QV p d y-(a*rock p m n y)*Flight.run p m y =
      a*levy p m y+(d.2.1-a*(V p).2.1)*y+(d.2.2-a*(V p).2.2) := by
  have he : d.1=stroke p d*(V p).1 := (div_mul_cancel₀ _ (stem h).ne).symm
  dsimp only
  have hh := (u.run_pos hy).ne'
  unfold rock tilt
  rw [mul_assoc (stroke p d) _ (Flight.run ..),sub_mul,div_mul_cancel₀ _ hh,div_mul_cancel₀ _ hh]
  unfold RV QV;rw [he];ring

end Chambers.Bautin.Sky.Press
