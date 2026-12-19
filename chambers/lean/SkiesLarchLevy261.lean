import SkiesLarchIntact261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale.Larch
open Skies.Median.Haven.Larch (Bank)
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Shelf (grade red rate)
open ChamberWeakBound (X label)
theorem exchange (h : Bank p) : red p p.A p.e=p.β := by
  unfold red
  rw [p.interpolate_e h.range.1 h.bank.ne',h.pole]
  ring
theorem grade_eq (h : Bank p) : grade p = (qsign p)*p.β+p.k*(1+p.A)^2*p.θ := h.grade
theorem rate_eq (h : Bank p) :
    Shelf.rate p= -(2*p.C*p.A+p.e)*p.direction.A-p.A*p.direction.e := by
  have ha := h.pos
  have hq := h.bank
  have hk := h.k_pos
  have hs : 1-p.q≠0 := hk.ne'
  simp only [Shelf.rate,grade,Shelf.power,red,Bautin.Sky.Press.V,Params.direction,FourCycles.Variation.b₀,
    FourCycles.Variation.lam,←h.ceiling,Ascend.ceiling,Params.t,Params.θ,Params.k]
  field_simp;ring

theorem red_rate (h : Bank p) :
    -(p.C+(1+p.q)*p.t^2)*p.direction.A-p.direction.e= -p.k*p.θ-p.β/(1+p.A) := by
  have ha := h.pos
  have hq := h.bank
  have hk : 1-p.q≠0 := h.k_pos.ne'
  rw [←exchange h]
  unfold red Params.direction Params.θ Params.k Params.t
  field_simp;ring

theorem drift_eq (h : Bank p) {i : ℝ} (hi : 0 ≤ i) :
    -(p.C+(1+p.q)*p.t^2)*(wind p i).1-(wind p i).2.1=drift p i := by
  rw [show -(p.C+(1+p.q)*p.t^2)*(wind p i).1-(wind p i).2.1=
    -(-(p.C+(1+p.q)*p.t^2)*p.direction.A-p.direction.e)-press p i by unfold wind;ring,red_rate h]
  have ha := h.pos
  unfold drift press
  rw [grade_eq h]
  field_simp
  unfold qsign Params.k;ring

theorem surge_eq (h : Bank p) {i : ℝ} (hi : 0 ≤ i) :
    (p.q*p.β+2*p.k*(1+p.A)*p.θ)*(wind p i).1+(qsign p)*drift p i=surge p i := by
  have ha := h.pos
  rw [wind_A]
  unfold surge drift press
  rw [grade_eq h]
  field_simp
  unfold X qsign Focused.strength Params.k;ring

theorem grade_D (h : Bank p) {i : ℝ} (hi : 0 ≤ i) :
    HasDerivAt (fun s => grade (move p (wind p i) s)) (surge p i) 0 := by
  let d := wind p i
  have h₁ := travel_A p d
  have h₂ := red_D p d
  rw [drift_eq h hi] at h₂
  have he := ((((h₁.const_mul p.q).sub_const p.k).fun_mul h₂).fun_add
    ((((h₁.const_add 1).pow 2).const_mul p.k).mul_const p.θ))
  apply he.congr_deriv
  simp only [stay,exchange h]
  rw [←surge_eq h hi]
  unfold qsign d;ring


theorem tangent (h:Bank p) (i:ℝ):Tangent p (wind p i):=by
  unfold Tangent wind
  rw [rate_eq h];ring
theorem grade_rev (h:Bank p) {i:ℝ} (hi:0 ≤ i):
    HasDerivAt (fun t=>grade (move p (-wind p i) t)) (-surge p i) 0:=by
  simpa only [Function.comp_def,mul_neg_one,←reverse] using
    ((grade_D h hi).comp_of_eq (0:ℝ) (hasDerivAt_neg 0) (neg_zero).symm)
end Chambers.Ascend.Basin.Vale.Larch
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Shelf (red)
open Vale (move wind press)
variable {i:ℝ}
open Birch (moss cap damping slide step step_D step_zero height_D charge fee width_D)
theorem red_D (h:Bank p) (i:ℝ):HasDerivAt
    (fun t=>let u:=Vale.move p (-wind p i) t;red u u.A u.e) (-p.k*p.θ-p.β/(1+p.A)+press p i) 0:=by
  apply (Vale.red_D p (-wind p i)).congr_deriv
  simp only [Prod.fst_neg,Prod.snd_neg,wind]
  linarith only [Vale.Larch.red_rate h]
set_option maxHeartbeats 1100000 in
theorem moss_D (h:Bank p) (hi:0 ≤ i) (hy:0<y):HasDerivAt
    (fun t=>moss (Vale.move p (-wind p i) t) (step p y t))
    (damping p y*moss p y+press p i*(y-i)/(p.A+y)) 0:=by
  have ha:=height_D (p:=p) i
  have hv:=step_D p y
  have hd:=((ha.const_mul p.k).fun_mul ((hv.const_mul (1+p.q)).sub_const p.q)).fun_sub
    ((hv.const_mul (1+p.q)).fun_mul ((hv.const_mul p.q).const_add p.k))
  have hk:=h.k_pos
  have hc:=h.pos
  have hs:p.k*step p y 0^2≠0:=by rw [step_zero];positivity
  have he:=((hd.const_mul (p.t^2)).fun_div ((hv.pow 2).const_mul p.k) hs).const_add p.θ
  apply ((red_D h i).fun_sub ((hv.const_sub 1).fun_mul he)).congr_deriv
  simp only [Pi.pow_apply,step_zero,Vale.stay,damping,moss,cap,slide,press,Vale.Larch.exchange h,Vale.Larch.grade_eq h]
  field_simp
  unfold X Vale.qsign Params.k;ring

theorem levy {L:ℝ→ℝ} {e:ℝ} (h:Bank p) (hd:HasDerivAt L e 0) (he:e+charge p*L 0<0):
    deriv (fun t=>L t/(X (Vale.move p (-wind p i) t))^6) 0<0:=by
  have hb:=h.broad
  have ha:=h.pos
  have hk: X (Vale.move p (-wind p i) 0)^6≠0:=by rw [Vale.stay];positivity
  have hv:HasDerivAt (fun t=>L t/(X (Vale.move p (-wind p i) t))^6) ((e+charge p*L 0)/(X p)^6) 0:=by
    apply (hd.fun_div ((width_D i).pow 6) hk).congr_deriv
    simp only [Pi.pow_apply,Vale.stay,charge]
    field_simp;ring
  rw [hv.deriv];exact div_neg_of_neg_of_pos he (pow_pos hb _)
theorem fee_D (h:Bank p) (hi:0<y) (hy:y< i) (hz:y<1) (hg:0<grade p) (hd:moss p y<0):
    deriv (fun t=>fee (Vale.move p (-wind p i) t) (step p y t)) 0<0:=by
  have ha:=h.tall
  have hw:=hi.trans hy
  have hk:=h.lift
  have hc:0<damping p y+charge p:=by
    unfold damping charge
    field_simp
    have he:p.k<1:=sub_lt_self 1 h.left
    linarith only [hk,hz,h.left,he,mul_pos hi h.k_pos]
  have hp:0<press p i:=div_pos hg (by positivity)
  apply levy h (moss_D h hw.le hi)
  rw [step_zero,Vale.stay]
  linarith only [mul_neg_of_pos_of_neg hc hd,
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (sub_neg.mpr hy)) (add_pos h.pos hi)]

end Chambers.Skies.Median.Haven.Larch