import BinestShape261

/-! Reciprocal root coordinates in the two-nest chart. The
left mark and its saddle have abscissas -A and -U. Right
abscissas are B and V. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel Chart
open Offset (Raw)

structure Data where
  q : ℝ
  A : ℝ
  X : ℝ
  B : ℝ
  Y : ℝ

namespace Data
variable (w : Data)
def P := 1+2*w.q
def C := w.q*w.A*w.X*w.B*w.Y
def E := w.q*((w.B+w.Y)*w.A*w.X-(w.A+w.X)*w.B*w.Y)
def D := w.q*(w.A+w.X-w.B-w.Y)
def J := w.q*(w.A*w.X+w.B*w.Y-(w.A+w.X)*(w.B+w.Y))
def chart (t : ℝ) : Raw := ⟨w.q,t,w.C,w.D,w.E,w.J+t,1⟩
def F (t : ℝ) := (w.chart t).make
def a := pt 1 (-w.A)
def b := pt 1 w.B
def x := pt 1 (-w.X)
def y := pt 1 w.Y
def rise := w.A+w.q*(w.A-w.X)
def fall := w.B+w.q*(w.B-w.Y)
def half := w.P*w.A*w.B
def left := w.half+w.A*(w.rise-w.fall)
def right := w.half-w.B*(w.rise-w.fall)

structure Roots : Prop where
  A : 0 < w.A
  B : 0 < w.B
  X : 0 < w.X
  Y : 0 < w.Y
  L : 0 < w.q*(w.A-w.X)
  R : 0 < w.q*(w.B-w.Y)

def region (t : ℝ) := (w.q < 0 ∧ t^2+4*(1-w.q)*w.C < 0) ∨ 0 < w.q ∧ w.q < 1
structure Valid (t : ℝ) : Prop where
  roots : w.Roots
  shape : w.region t
  orient : 0 < w.P*t

variable {t : ℝ}
theorem rectangular (t : ℝ) : Rect (w.F t) := by simp [F,Raw.make,Rect]
theorem form (t : ℝ) : w.F t = rect (w.J+t) w.D w.E w.q t w.C 1 := rfl
theorem parameter (t : ℝ) : w.F t 6 = 1 := rfl
theorem poly (t u : ℝ) : quartic (w.F t) u = w.q*(u+w.A)*(u+w.X)*(u-w.B)*(u-w.Y) := by
  rw [form,rect_q];unfold C D E J;ring

theorem rateL (hA : w.A ≠ 0) (t : ℝ) : tr (w.F t) w.a = (t-w.left)/w.A := by
  rw [form,rect_tr];unfold a pt D left half rise fall P;dsimp only
  field_simp;ring
theorem rateR (hB : w.B ≠ 0) (t : ℝ) : tr (w.F t) w.b = (w.right-t)/w.B := by
  rw [form,rect_tr];unfold b pt D right half rise fall P;dsimp only
  field_simp;ring

theorem detL (hA : w.A ≠ 0) (t : ℝ) :
    det (w.F t) w.a = w.q*(w.A-w.X)*(w.A+w.B)*(w.A+w.Y)/w.A := by
  rw [form,rect_det];unfold a pt D C E;dsimp only;field_simp;ring
theorem detR (hB : w.B ≠ 0) (t : ℝ) :
    det (w.F t) w.b = w.q*(w.B-w.Y)*(w.B+w.A)*(w.B+w.X)/w.B := by
  rw [form,rect_det];unfold b pt D C E;dsimp only;field_simp;ring
theorem detX (hX : w.X ≠ 0) (t : ℝ) :
    det (w.F t) w.x = -(w.q*(w.A-w.X)*(w.X+w.B)*(w.X+w.Y)/w.X) := by
  rw [form,rect_det];unfold x pt D C E;dsimp only;field_simp;ring
theorem detY (hY : w.Y ≠ 0) (t : ℝ) :
    det (w.F t) w.y = -(w.q*(w.B-w.Y)*(w.Y+w.A)*(w.Y+w.X)/w.Y) := by
  rw [form,rect_det];unfold y pt D C E;dsimp only;field_simp;ring

theorem sides (h : w.Roots) : 0 < w.a.2 ∧ w.b.2 < 0 :=
  ⟨div_pos_of_neg_of_neg (by norm_num) (neg_neg_of_pos h.A),div_neg_of_neg_of_pos (by norm_num) h.B⟩

theorem poles (h : w.Roots) (t : ℝ) :
    vel (w.F t) w.a = 0 ∧ vel (w.F t) w.b = 0 ∧ vel (w.F t) w.x = 0 ∧ vel (w.F t) w.y = 0 := by
  have hr := w.rectangular t
  exact ⟨(hr.root (neg_ne_zero.mpr h.A.ne')).mpr (by simp [poly]),
    (hr.root h.B.ne').mpr (by simp [poly]),(hr.root (neg_ne_zero.mpr h.X.ne')).mpr (by simp [poly]),
    (hr.root h.Y.ne').mpr (by simp [poly])⟩

theorem indices (h : w.Roots) (t : ℝ) :
    0 < det (w.F t) w.a ∧ 0 < det (w.F t) w.b ∧ det (w.F t) w.x < 0 ∧ det (w.F t) w.y < 0 := by
  rw [detL _ h.A.ne',detR _ h.B.ne',detX _ h.X.ne',detY _ h.Y.ne',neg_lt_zero,neg_lt_zero]
  obtain ⟨a,b,x,y,l,r⟩ := h
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

theorem all (h : w.Roots) {p : Plane} (hp : vel (w.F t) p = 0) :
    p = w.a ∨ p = w.x ∨ p = w.b ∨ p = w.y :=
  (w.rectangular t).four (w.parameter t) one_ne_zero (left_ne_zero_of_mul h.L.ne')
    (fun u => by rw [poly];ring) hp

theorem simple (h : w.Roots) (t : ℝ) : SimpleZeros (w.F t) := by
  intro p hp
  obtain ⟨a,b,x,y⟩ := w.indices h t
  rcases w.all h hp with rfl|rfl|rfl|rfl
  · exact a.ne'
  · exact x.ne
  · exact b.ne'
  exact y.ne

theorem marks (h : w.Roots) {p : Plane} (hp : vel (w.F t) p = 0) (hd : 0 < det (w.F t) p) :
    p = w.a ∨ p = w.b := by
  obtain ⟨_,_,hx,hy⟩ := w.indices h t
  rcases w.all h hp with rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact (hx.not_ge hd.le).elim
  · exact .inr rfl
  exact (hy.not_ge hd.le).elim

theorem sign (h : w.Roots) : 0 < w.q*w.C := by
  have ht := mul_pos (mul_pos h.A h.B) (mul_pos h.X h.Y)
  unfold C;linarith only [mul_pos (sq_pos_of_ne_zero (left_ne_zero_of_mul h.L.ne')) ht]

theorem inf (h : w.Valid t) : ¬badInfinity (w.F t) ∧ leadingTag (w.F t) = 0 := by
  have he : leadResultant (w.F t) = w.q*w.C := by simp [form,rect,leadResultant,Binary.resultant]
  have hu := he.symm ▸ w.sign h.roots
  constructor
  · apply infinity_regular ((leading_polynomial _).mpr (.inl hu.ne'))
    rw [horizontal_delta (w.rectangular t).2.2.1]
    have hd : disc (w.F t) = t^2+4*(1-w.q)*w.C := by simp [disc,kappa,beta,form,rect]
    rw [hd,show kappa (w.F t) = 1-w.q from rfl]
    rcases h.shape with ⟨a,b⟩|⟨a,b⟩
    · exact mul_ne_zero (pow_ne_zero _ (sub_pos.mpr (a.trans zero_lt_one)).ne') b.ne
    have := pos_of_mul_pos_right (w.sign h.roots) a.le
    positivity
  change (if leadResultant (w.F t) < 0 then _ else _) = _
  rw [ite_eq_right hu.not_gt]

end Data
end Chambers.Binest
