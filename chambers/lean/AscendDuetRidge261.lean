import AscendDuetFocal261

/-! Padded coordinates on the ordinary second-order sheet. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Shelf (Site grade room red)
variable {p : Params} {a b : ℝ}

def endA (p : Params) := (4-2*p.q)/(1+2*p.q)
def crest (p : Params) (a : ℝ) := (p.C+(1+p.q)*p.t^2)*(1-a)+p.k*p.θ*(1+a)^2/(p.q*a-p.k)
def ridge (p : Params) (a b : ℝ) : Site := ((p.q,p.C),a,crest p a-b,0)
def tip (p : Params) : Site := ridge p (endA p) 0

structure Place (p : Params) (a : ℝ) : Prop where
  pos : 0<a
  lower : p.k<p.q*a
  room : 0<Shelf.room p a

theorem Zone.place (h : Zone p) : Place p p.A := ⟨h.pos,h.left_end,h.room⟩

theorem end_place (h : LargerSide p) (hq : 1/3<p.q) : Place p (endA p) := by
  have hp := h.right
  have hl := h.left
  have hh : 0<1+2*p.q := by linarith
  constructor
  · exact div_pos (by linarith) hh
  · rw [endA,←mul_div_assoc,lt_div_iff₀ hh,Params.k]
    linarith only [hq]
  unfold Shelf.room endA
  rw [sub_pos,←mul_div_assoc,div_lt_iff₀ hh,Params.k]
  linarith only [hq]

theorem floor_red (h : LargerSide p) (hg : height p (base p)=0) : red p p.A p.e=p.β := by
  unfold red
  rw [p.interpolate_e h.pos h.hp.2.2.2,pole_of h hg]
  ring

theorem ridge_region (hp : LargerSide p) (ha : Place p a) : LargerSide (param (ridge p a b)) :=
  ⟨ha.pos,hp.left,hp.right,hp.contrast,hp.theta⟩

theorem ridge_zone (hp : LargerSide p) (ha : Place p a) (hb : 0≤b) : Zone (param (ridge p a b)) := by
  let v := ridge p a b
  have hv : height (param v) (base (param v))=0 := Shelf.height_form _
  have hw := ridge_region (b:=b) hp ha
  refine ⟨hw,?_,hv,ha.lower,ha.room⟩
  rw [←floor_red hw hv]
  change 0<red p a (crest p a-b)
  have he := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (left_k hp) hp.theta)
    (sq_pos_of_pos (add_pos zero_lt_one ha.pos))) (sub_pos.mpr ha.lower)
  unfold red crest
  linarith only [he,hb]

theorem grade_pad (ha : p.k<p.q*p.A) : grade p=(p.q*p.A-p.k)*(crest p p.A-p.e) := by
  have hv := (sub_pos.mpr ha).ne'
  unfold grade Shelf.power red crest
  field_simp;ring

theorem ridge_grade (ha : Place p a) : grade (param (ridge p a b))=(p.q*a-p.k)*b := by
  rw [grade_pad ha.lower]
  change (p.q*a-p.k)*(crest p a-(crest p a-b))=_
  ring

def gradient (p : Params) (a : ℝ) :=
  -(p.C+(1+p.q)*p.t^2)+p.k*p.θ*(1+a)*(2*(p.q*a-p.k)-p.q*(1+a))/(p.q*a-p.k)^2

theorem crest_D (ha : Place p a) : HasDerivAt (crest p) (gradient p a) a := by
  let d := hasDerivAt_id' a
  have he := (sub_pos.mpr ha.lower).ne'
  apply (((d.const_sub 1).const_mul (p.C+(1+p.q)*p.t^2)).fun_add
    ((((d.const_add 1).fun_pow 2).const_mul (p.k*p.θ)).div
      ((d.const_mul p.q).sub_const p.k) he)).congr_deriv
  unfold gradient
  simp;ring

def curve (p : Params) (a : ℝ) := (-p.k*p.θ)*(5-(1+2*p.q)*(1+a))/(p.q*a-p.k)^2
theorem crest_slope (hp : LargerSide p) (ha : Place p a) (hb : 0≤b) :
    let v := param (ridge p a b)
    v.direction.A*gradient p a-v.direction.e=curve p a-b/(1+a) := by
  let z := ridge_zone hp ha hb
  let v := param (ridge p a b)
  have hr := Shelf.red_rate z.toLargerSide z.flat.focus
  rw [←Shelf.red_eq z.flat.focus] at hr
  change -(p.C+(1+p.q)*p.t^2)*v.direction.A-v.direction.e=
      -p.k*p.θ-red p a (crest p a-b)/(1+a) at hr
  have hs : v.direction.A=room p a/(1+a) := Shelf.step v
  have hj := (sub_pos.mpr ha.lower).ne'
  have hA := ha.pos
  change v.direction.A*gradient p a-v.direction.e=_
  unfold gradient
  rw [show v.direction.A*(_+_)-v.direction.e=
    (-(p.C+(1+p.q)*p.t^2)*v.direction.A-v.direction.e)+
    v.direction.A*(p.k*p.θ*(1+a)*(2*(p.q*a-p.k)-p.q*(1+a))/(p.q*a-p.k)^2) by ring,hr,hs]
  unfold room red crest curve
  field_simp
  unfold Params.k;ring

end Chambers.Ascend.Duets
