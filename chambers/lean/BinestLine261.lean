import BinestStep261

/-! A secant perturbation in the one-direction sector.
The velocity parallel to the common direction on both secants
is changed while the weak trace stays zero. -/
open Set
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine

variable (w : Data)
def Z := w.A*w.B
def V := w.X*w.Y
def I := w.A-w.B
def O := w.X-w.Y
def k := w.right-w.q*(w.Z+w.V)
def W := w.k+w.Z
def drift := w.rise-w.fall
def target := w.drift/w.W
def L (p : Plane) := p.1+w.I+w.Z*p.2
def H (p : Plane) := p.1+w.O+w.V*p.2
def eta (c : ℝ) := c*w.W-w.drift
def force : Coeff := ![w.k*w.I,w.k,w.k*(w.Z+w.I*w.B),0,w.k*w.B,w.k*w.Z*w.B,
  w.I,1,w.Z+w.I*w.B,0,w.B,w.Z*w.B]
def alt (c : ℝ) : Coeff := w.wall+c • w.force

theorem k_formula : w.k=w.B^2+w.q*(w.B-w.Y)*(w.B+w.X) := by
  unfold k right half P Z V rise fall;ring

theorem split_x (p : Plane) : (vel w.wall p).1=w.q*w.L p*w.H p+w.k*normal p := by
  simp [wall,form,Chart.rect,vel,hom,normal,L,H,I,O,k,D,E,J,C,V,Z];ring
theorem alt_y (c : ℝ) (p : Plane) :
    (vel (w.alt c) p).2=normal p+c*w.L p*(1+w.B*p.2) := by
  simp [alt,force,wall,form,Chart.rect,vel,hom,normal,L];ring
theorem alt_x (c : ℝ) (p : Plane) :
    (vel (w.alt c) p).1=w.q*w.L p*w.H p+w.k*(vel (w.alt c) p).2 := by
  rw [alt_y]
  have he := w.split_x p
  simp [alt,force,vel,hom,L] at he ⊢
  linarith only [he]
theorem alt_cross (c : ℝ) (p : Plane) :
    wedge (vel w.wall p) (vel (w.alt c) p)=w.q*c*w.L p^2*(1+w.B*p.2)*w.H p := by
  rw [wedge,split_x,wall_y,alt_x,alt_y];ring
theorem divergence (c : ℝ) (p : Plane) :
    tr (w.alt c) p=(w.P+c*w.B)*w.L p+w.eta c*(1+w.B*p.2) := by
  simp [alt,tr,force,wall,form,Chart.rect,eta,W,L,I,Z,D,P,drift,right,half,rise,fall];ring

theorem normal_eq (p : Plane) :
    normal p=p.2*w.H p+(1-w.X*p.2)*(1+w.Y*p.2) := by
  unfold H O V normal;ring
theorem normal_left (p : Plane) :
    normal p=p.2*w.L p+(1-w.A*p.2)*(1+w.B*p.2) := by unfold L I Z normal;ring
theorem lines (p : Plane) :
    w.H p-w.L p=(w.X-w.A)*(1+w.B*p.2)+(w.Y-w.B)*(w.X*p.2-1) := by
  unfold H O V L I Z;ring
theorem l_mark (ha : w.A ≠ 0) : w.L w.a=0 := by
  simp [L,a,Chart.pt,I,Z];field_simp;ring
theorem r_mark (hb : w.B ≠ 0) : w.L w.b=0 := by
  simp [L,b,Chart.pt,I,Z];field_simp;ring
theorem altL (ha : w.A ≠ 0) (c : ℝ) : tr (w.alt c) w.a=w.eta c*(1+w.B*w.a.2) := by
  rw [divergence,l_mark _ ha,mul_zero,zero_add]
theorem altR (hb : w.B ≠ 0) (c : ℝ) : tr (w.alt c) w.b=0 := by
  rw [divergence,r_mark _ hb,mul_zero,zero_add]
  have he : 1+w.B*w.b.2=0 := by unfold b Chart.pt;dsimp only;field_simp;ring
  rw [he,mul_zero]

variable {w}
theorem Roots.k (h : w.Roots) : 0 < w.k := by
  rw [k_formula];exact add_pos (sq_pos_of_pos h.B) (mul_pos h.R (add_pos h.B h.X))
theorem Roots.W (h : w.Roots) : 0 < w.W := add_pos h.k (mul_pos h.A h.B)
theorem Roots.target (h : w.Roots) : w.target * w.W = w.drift := div_mul_cancel₀ _ h.W.ne'
theorem Roots.far (h : w.Roots) (hq : w.q < 0) : w.A < w.X ∧ w.B < w.Y :=
  ⟨sub_neg.mp (neg_of_mul_pos_right h.L hq.le),sub_neg.mp (neg_of_mul_pos_right h.R hq.le)⟩
theorem Roots.separated (h : w.Roots) (hq : w.q < 0) {p : Plane} (hp : 1<w.X*p.2) :
    w.L p < w.H p := by
  have hy := pos_of_mul_pos_right (zero_lt_one.trans hp) h.X.le
  have he := h.far hq
  rw [←sub_pos,lines]
  exact add_pos (mul_pos (sub_pos.mpr he.1) (add_pos zero_lt_one (mul_pos h.B hy)))
    (mul_pos (sub_pos.mpr he.2) (sub_pos.mpr hp))

end Chambers.Binest.Data
