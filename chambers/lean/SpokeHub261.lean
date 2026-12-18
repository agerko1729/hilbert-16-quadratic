import SpokeRise261

/-! The two off-axis roots of the secant form have opposite
    ordinates. Their order along a trace shift is strict. -/
open Set Filter
noncomputable section
namespace Chambers.Twin.Pair
variable {a : Pair} {s t x y : ℝ}

def gapR (a : Pair) := a.v*(1-a.ρ^2)
def linearR (a : Pair) (t : ℝ) := t-a.β+a.ρ*(2*a.v*a.μ+a.β)
def offsetR (a : Pair) := a.v*a.μ^2+a.g-a.c
def notch (a : Pair) (y : ℝ) : Plane := (a.ρ+a.μ*y,y)
def traceR (a : Pair) (t y : ℝ) := tr (a.form (t-a.β)) (a.notch y)
structure Hub (a : Pair) (t y : ℝ) : Prop where
  side : 0<a.μ*y
  eq : a.cross*y^2 + a.linearR t*y = a.gapR

theorem RailData.gap_pos (h : a.RailData) : 0<a.gapR :=
  mul_pos h.good.2.1 (sub_pos.mpr h.good.2.2)

theorem Hub.zero (u : a.Hub t y) : vel (a.form (t-a.β)) (a.notch y)=0 := by
  have hu := u.eq
  unfold gapR linearR cross at hu
  rw [a.motion]
  ext <;> simp [notch]
  linear_combination hu

theorem Hub.nonzero (u : a.Hub t y) : y≠0 := by
  intro hy;have hu := u.side; rw [hy,mul_zero] at hu;exact lt_irrefl _ hu

theorem Hub.trace (u : a.Hub t y) : a.traceR t y*y =
    a.gapR-a.offsetR*y^2-2*a.v*a.μ*a.ρ*y := by
  have hu := u.eq
  unfold gapR linearR cross at hu
  simp [traceR,form,notch,tr,gapR,offsetR]
  linear_combination hu

theorem RailData.of_active (h : a.RailData) {p : Plane}
    (hv : vel (a.form (t-a.β)) p=0) (hy : p.2≠0) (hx : a.ρ≤p.1) :
    a.Hub t p.2 ∧ p=a.notch p.2 := by
  have hu := (a.other h.good hv hy).1
  have hr := congrArg Prod.snd hv
  rw [a.motion,hu] at hr
  refine ⟨⟨lt_of_le_of_ne (by linarith only [hx,hu]) (mul_ne_zero h.skew hy).symm,?_⟩,
    Prod.ext hu rfl⟩
  unfold Pair.cross linearR gapR
  dsimp at hr
  linear_combination hr

def saddleRoot (a : Pair) (t : ℝ) :=
  ((if 0<a.μ then 1 else -1)*Real.sqrt ((a.linearR t)^2+4*a.cross*a.gapR)-a.linearR t)/(2*a.cross)

theorem RailData.hub (h : a.RailData) (t : ℝ) : a.Hub t (a.saddleRoot t) := by
  let e := a.linearR t
  let Q := Real.sqrt (e^2+4*a.cross*a.gapR)
  have hh := mul_pos h.cross h.gap_pos
  have hs : Q^2=e^2+4*a.cross*a.gapR := Real.sq_sqrt (by nlinarith only [hh,sq_nonneg e])
  have hv : 0≤Q := Real.sqrt_nonneg _
  have hc : 0<2*a.cross := mul_pos (by norm_num) h.cross
  change a.Hub _ (((if 0<a.μ then 1 else -1)*Q-e)/(2*a.cross))
  rcases lt_or_gt_of_ne h.skew with hm|hm
  · rw [ite_eq_right hm.not_gt,neg_one_mul]
    refine ⟨mul_pos_of_neg_of_neg hm (div_neg_of_neg_of_pos (by nlinarith only [hs,hv,hh]) hc),?_⟩
    change a.cross*((-Q-e)/(2*a.cross))^2+e*((-Q-e)/(2*a.cross))=a.gapR
    field_simp [h.cross.ne']
    nlinarith only [hs]
  rw [ite_eq_left hm,one_mul]
  refine ⟨mul_pos hm (div_pos (by nlinarith only [hs,hv,hh]) hc),?_⟩
  change a.cross*((Q-e)/(2*a.cross))^2+e*((Q-e)/(2*a.cross))=a.gapR
  field_simp [h.cross.ne']
  nlinarith only [hs]

theorem Hub.product (u : a.Hub s x) (w : a.Hub t y) : 0<x*y := by
  rcases mul_pos_iff.mp u.side with h|h <;> rcases mul_pos_iff.mp w.side with k|k
  · exact mul_pos h.2 k.2
  · exact (k.1.not_gt h.1).elim
  · exact (h.1.not_gt k.1).elim
  exact mul_pos_of_neg_of_neg h.2 k.2

theorem Hub.change (u : a.Hub s x) (w : a.Hub t y) :
    (a.cross*(x*y)+a.gapR)*(x-y) = (t-s)*(x*y) := by
  have hu := u.eq
  have hw := w.eq
  unfold linearR at hu hw
  linear_combination y*hu-x*hw

theorem Hub.shrinks (u : a.Hub s x) (w : a.Hub t y) (h : a.RailData) (hst : s<t) : y<x := by
  have hr := mul_pos (sub_pos.mpr hst) (u.product w)
  rw [←u.change w] at hr
  exact sub_pos.mp (pos_of_mul_pos_right hr (add_pos (mul_pos h.cross (u.product w)) h.gap_pos).le)

theorem Hub.unique (u : a.Hub s x) (w : a.Hub s y) (h : a.RailData) : x=y := by
  have he := u.change w
  rw [sub_self,zero_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (add_pos (mul_pos h.cross (u.product w)) h.gap_pos).ne')

theorem Hub.rises (u : a.Hub s x) (h : a.RailData) (hu : 0<a.traceR s x) : a.Rises s := by
  intro p hv hy hx
  obtain ⟨w,he⟩ := h.of_active hv hy hx
  rw [he,←u.unique w h]
  exact hu

end Chambers.Twin.Pair