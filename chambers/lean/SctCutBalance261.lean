import SctWallTest261

/-! At resonance the limiting flux has one zero
    direction. A simultaneous shift of the two
    affine factors supplies a strictly positive
    first variation there. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Dulac (V)
variable (P : Base) (r : ℝ)
def expon := 2*load P r
def topLine (s : ℝ) := Cut.ramp P r (1-s) 0
def lowLine (s : ℝ) := Cut.ramp P r (1-s*expon P r) (drift P r)
def yLow := -(bend P r+drift P r)-drift P r*load P r
def yTop := -bend P r

def xLow (s : ℝ) (q : Plane) :=
  let x:=cross P r q
  expon P r*(-drift P r*x.1^2+(s*expon P r-1)*x.1*x.2+(bend P r+drift P r)*x.2^2)
def xTop (s : ℝ) (q : Plane) :=
  let x:=cross P r q
  (s-1)*x.1*x.2+bend P r*x.2^2

def yAmount (δ : ℝ) (x : ℝ×(Plane×Plane)) :=
  total (expon P r) δ (lowLine P r x.1,topLine P r x.1,x.2.1,yLow P r,yTop P r)
def xAmount (δ : ℝ) (x : ℝ×(Plane×Plane)) :=
  total (expon P r) δ (lowLine P r x.1,topLine P r x.1,x.2.1,xLow P r x.1 x.2.2,xTop P r x.1 x.2.2)
def allAmount (δ : ℝ) (x : ℝ×(Plane×Plane)) :=
  (cross P r x.2.2).2^2*yAmount P r δ x+x.1*xAmount P r δ x

theorem value_low (p : Plane) : V (lowLine P r 0) p=1-(cross P r p).1+drift P r*(cross P r p).2 := by
  rw [lowLine,intercept];ring
theorem value_top (p : Plane) : V (topLine P r 0) p=1-(cross P r p).1 := by rw [topLine,intercept];ring

variable {P r} {p q : Plane} {δ : ℝ}

theorem Far.scale (h : Far P r) (s : ℝ) :
    v P (expon P r) (topLine P r s)=lowLine P r s := by
  have he := h.ramp (1-s*expon P r)
  unfold lowLine;rw [←he]
  ext <;> simp only [v,expon,topLine,Cut.ramp] <;> ring

theorem Far.split (h : Far P r) (hd : 0<δ) (s : ℝ) (p q : Plane) :
    avg (expon P r) (topLine P r s) δ (P,p,q)=allAmount P r δ (s,p,q) := by
  let w:=topLine P r s
  let u:=lowLine P r s
  let e:=expon P r
  have hx : R P w q=(cross P r q).2^2*yTop P r+s*xTop P r s q := by
    unfold w topLine;rw [h.residual];unfold shape yTop xTop;ring
  have hy : R P u q=(cross P r q).2^2*yLow P r+s*xLow P r s q := by
    unfold u lowLine;rw [h.residual];unfold shape yLow xLow;ring
  change total e δ (v P e w,w,p,R P (v P e w) q,R P w q)=_
  rw [show v P e w=u from h.scale s,hx,hy]
  exact total_split h.scores.2.1 hd _ _ _ _ _ _

theorem Far.contA (h : Far P r) (hd : 0<δ) :
    Continuous (xAmount P r δ) ∧ Continuous (yAmount P r δ) ∧ Continuous (allAmount P r δ) := by
  have ht:=cont_total (show 1<expon P r from h.scores.2.1) hd
  have hL : Continuous (lowLine P r) := by unfold lowLine Cut.ramp;fun_prop
  have hT : Continuous (topLine P r) := by unfold topLine Cut.ramp;fun_prop
  have hC : Continuous (cross P r) := by unfold cross;fun_prop
  have hx : Continuous (xAmount P r δ) := by unfold xAmount xLow xTop;fun_prop
  have hy : Continuous (yAmount P r δ) := by unfold yAmount;fun_prop
  exact ⟨hx,hy,by unfold allAmount;fun_prop⟩

theorem Far.ySign (h : Far P r) (hb : P.d=0) (hp : feasible P p) (hd : 0<δ) (hg : δ≤1)
    (hu : δ<V (lowLine P r 0) p) (q : Plane) : 0<yAmount P r δ (0,p,q) := by
  have hw := (h.chord p).trans_le (hp.1.weak h.between.1 h.between.2)
  have he := h.balance hb
  have hV : 0<V (topLine P r 0) p := (value_top P r p).symm ▸ (h.sector hp).1
  have hm : 0< -(2*load P r)*drift P r := mul_pos_of_neg_of_neg
    (neg_neg_of_pos (zero_lt_one.trans h.scores.2.1)) h.scores.2.2
  apply total_pos (show 1<expon P r from h.scores.2.1) hd hg hu.le hV.le
  · unfold yLow yTop expon
    linarith only [he,hm]
  unfold yLow yTop expon
  rw [value_top,value_low]
  linarith only [mul_le_mul_of_nonneg_left hw hm.le,congrArg ((1-(cross P r p).1)*·) he]

theorem Far.xSign (h : Far P r) (hp : feasible P p) (hd : 0<δ) (hg : δ≤1)
    (hu : δ<V (lowLine P r 0) p) (hq : q≠0) (hy : (cross P r q).2=0) :
    0<xAmount P r δ (0,p,q) := by
  have hx : (cross P r q).1≠0 := fun e=>h.cross_ne hq (Prod.ext e hy)
  have hn : 0<xLow P r 0 q := by
    simp only [xLow,hy,mul_zero,add_zero,zero_pow (by norm_num : 2≠0)]
    exact mul_pos (zero_lt_one.trans h.scores.2.1) (mul_pos (neg_pos.mpr h.scores.2.2) (sq_pos_of_ne_zero hx))
  have he : xTop P r 0 q=0 := by simp [xTop,hy]
  have hv : 0<V (topLine P r 0) p := (value_top P r p).symm ▸ (h.sector hp).1
  apply total_pos (show 1<expon P r from h.scores.2.1) hd hg hu.le hv.le
  · rw [he,mul_zero];exact hn
  rw [he,mul_zero,zero_mul];exact (mul_pos hn hv).le
end Chambers.Sct.Cut