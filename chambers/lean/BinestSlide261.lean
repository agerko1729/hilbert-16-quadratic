import BinestBand261

/-! Fix the upper pair and dilate the lower pair in the
three-direction sector on the lower trace wall. -/
open Set
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine
def slide (w : Data) (r : ℝ) : Data := ⟨w.q,w.A,w.X,r*w.B,r*w.Y⟩
def wall (w : Data) := w.F w.right
def frame (w : Data) (r : ℝ) : Matrix2 := ((r,0),(-(r-1)*w.A*w.X,1))
def delta0 (w : Data) (r : ℝ) : Plane := ((r-1)*(w.A+w.X),0)
def stretch (w : Data) (r : ℝ) (p : Plane) := act (w.frame r) p+w.delta0 r
def cost (w : Data) (r : ℝ) := (r*w.fall*w.B+(1-w.q)*w.A*w.X)/w.q

variable (w : Data) (r s : ℝ)
theorem slide_one : w.slide 1 = w := by simp [slide]
theorem slide_slide : (w.slide r).slide s = w.slide (s*r) := by simp [slide,mul_assoc]
theorem slide_fall : (w.slide r).fall = r*w.fall := by unfold slide fall;dsimp only;ring
theorem slide_rise : (w.slide r).rise = w.rise := rfl
theorem slide_right : (w.slide r).right = r*(w.right+(r-1)*w.B*w.fall) := by
  rw [right,slide_fall,slide_rise];unfold right half P slide;dsimp only;ring
theorem frame_det : determinant (w.frame r) = r := by simp [frame,determinant,wedge]
theorem stretch_y (p : Plane) : (w.stretch r p).2 = p.2 := by simp [stretch,act,frame,delta0]

theorem stretch_a (ha : w.A ≠ 0) : w.stretch r w.a = w.a := by
  ext <;> simp [stretch,a,frame,delta0,act,Chart.pt]
  field_simp;ring

theorem stretch_x (hx : w.X ≠ 0) : w.stretch r w.x = w.x := by
  ext <;> simp [stretch,x,frame,delta0,act,Chart.pt]
  field_simp;ring

variable {w r}
theorem Roots.rising (h : w.Roots) : 0 < w.rise := add_pos h.A h.L
theorem Roots.falling (h : w.Roots) : 0 < w.fall := add_pos h.B h.R
theorem Roots.slide (h : w.Roots) (hr : 0 < r) : (w.slide r).Roots :=
  ⟨h.A,mul_pos hr h.B,h.X,mul_pos hr h.Y,h.L,by
    change 0 < w.q*(r*w.B-r*w.Y);linarith only [mul_pos hr h.R]⟩

theorem Valid.slide (h : w.Valid w.right) (hq : 0 < w.q) (hr : 1 ≤ r) :
    (w.slide r).Valid (w.slide r).right := by
  have ht := (h.shape.resolve_left (fun he => hq.not_gt he.1))
  have hp : 0 < w.P := by unfold P;linarith
  have ha := zero_lt_one.trans_le hr
  have hb := pos_of_mul_pos_right h.orient hp.le
  refine ⟨h.roots.slide ha,.inr ht,?_⟩
  rw [slide_right]
  exact mul_pos hp (mul_pos ha (add_pos_of_pos_of_nonneg hb
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) h.roots.B.le) h.roots.falling.le)))

theorem Roots.right_present (h : w.Roots) : Tests.Present (field w.wall) w.b := by
  left;rw [field_trace,wall,rateR _ h.B.ne',sub_self,zero_div]
theorem aligned (h : w.Valid w.right) (he : w.rise=w.fall) : w.Band w.right := by
  refine ⟨h,.inl ?_,h.roots.right_present⟩
  simp [field_trace,rateL _ h.roots.A.ne',left,right,he]
theorem Roots.active (h : w.Roots) (he : w.fall < w.rise) : tr w.wall w.a < 0 := by
  rw [wall,rateL _ h.A.ne']
  apply div_neg_of_neg_of_pos _ h.A
  unfold left right
  linarith only [mul_pos (add_pos h.A h.B) (sub_pos.mpr he)]
theorem Band.upper (h : w.Band w.right) (hq : 0 < w.q) : w.fall ≤ w.rise := by
  have hs : w.slope < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hq) (by unfold P;linarith)
  have he := nonpos_of_mul_nonneg_right h.order.1 hs
  unfold left right at he
  by_contra! hn
  linarith only [he,mul_pos (add_pos h.valid.roots.A h.valid.roots.B) (sub_pos.mpr hn)]

theorem Roots.expensive (h : w.Roots) (hq : 0 < w.q) (hq' : w.q < 1) (hr : 0 < r) :
    r*(w.B-w.Y)^2 < w.cost r := by
  apply (lt_div_iff₀ hq).mpr
  unfold fall
  linarith only [mul_pos (mul_pos (sub_pos.mpr hq') h.A) h.X,mul_pos hr (sq_pos_of_pos h.B),
    mul_pos (mul_pos hr h.R) h.Y]

end Chambers.Binest.Data
