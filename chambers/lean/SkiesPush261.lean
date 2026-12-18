import SkiesModel261

/-! The normalized drift and its pushforward to another value
of the opposite abscissa. -/
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Drift
open Chambers.Affine Wheel
variable (d : Drift)

def F (X : ℝ) := d.k*(X-d.w)*(X+d.q)*(X+d.s)/X^2
def speed (p P X v : ℝ) : Plane :=
  (H X p*((d.F X+v*d.J X v p)*H X P-X*v*(1+v/(2*H X P))),H X p*v/X)

variable {d} {p P X v : ℝ} (h : d.Good p)
namespace Good
include h
theorem vel_U (hx : 0<X) (u : ℝ) :
    vel (d.f p) (u+X-d.w,1/X-1/d.w)=
      (d.F X*(X+p)+d.D X p*u/X+d.k*u^2-X*u,u/X) := by
  rw [eval]
  unfold F D beta N W L c Q
  ext <;> dsimp [beta] <;> field_simp [hx.ne',h.hw.ne'] <;> ring

theorem vel_pos (hx : 0<X) : vel (d.f p) (d.pos p X v)=d.speed p p X v := by
  have ht := H_pos (add_pos hx h.hp)
  unfold pos speed
  rw [h.vel_U hx,J,←H_sq (add_pos hx h.hp).le]
  ext <;> dsimp <;> field_simp [ht.ne',hx.ne']
  ring

theorem order (hp : p≤P) (hx : 0<X) (hv : -(H X p)^3≤X*v) :
    0≤wedge (vel (d.f p) (d.pos p X v)) (d.speed P p X v) := by
  rw [h.vel_pos hx]
  have he : wedge (d.speed p p X v) (d.speed P p X v)=
      (H X p)^2*H X P*v^2*(d.J X v p-d.J X v P)/X := by unfold speed wedge;dsimp;ring
  rw [he]
  have hh := H_pos (add_pos hx (h.hp.trans_le hp))
  have hg := sub_nonneg.mpr (h.damp hx hv hp)
  positivity

theorem bound (hx : 0<X) (_h₁ : 0<X+d.q) (h₂ : 0<X+d.s)
    (hl : 0≤d.L (d.pos p X v)) : -(H X p)^3 ≤ X*v := by
  have he : d.L (d.pos p X v)*X = v*H X p*X+(X+d.q)*(X+d.s) := by
    unfold L pos c;dsimp;field_simp [hx.ne',h.hw.ne'];ring
  have hu : (X+d.q)*(X+d.s) ≤ (X+p)^2 := by
    rw [pow_two]
    exact mul_le_mul (add_le_add_right h.h₁.le X) (add_le_add_right h.h₂.le X) h₂.le (add_pos hx h.hp).le
  rw [←H_sq (add_pos hx h.hp).le] at hu
  apply le_of_mul_le_mul_right _ (H_pos (add_pos hx h.hp))
  linarith only [he,hu,mul_nonneg hl hx.le]

theorem inward (hp : p≤P) {x : Plane} (hs : x∈d.strip) (hl : 0≤d.L (d.map P p x)) :
    0≤wedge (vel (d.f p) (d.map P p x)) (d.speed P p (d.Z x) (d.V P x)) := by
  have hz : 0<d.Z x := one_div_pos.mpr hs.1
  have hh (q : ℝ) (hq : 0<1+q*d.Y x) : 0<d.Z x+q := by
    rw [show d.Z x+q=(1+q*d.Y x)/d.Y x by unfold Z;field_simp [hs.1.ne']]
    exact div_pos hq hs.1
  exact h.order hp hz (h.bound hz (hh _ hs.2.1) (hh _ hs.2.2) hl)

variable {x : ℝ → Plane} {a t : ℝ}
theorem rate (hg : d.Good P) (hy : 0<d.Y (x t))
    (hd : HasDerivAt x (a • vel (d.f p) (x t)) t) :
    HasDerivAt (d.map p P ∘ x) (a • d.speed p P (d.Z (x t)) (d.V p (x t))) t := by
  let X := d.Z (x t)
  let v := d.V p (x t)
  have hx : 0<X := one_div_pos.mpr hy
  have hH := H_pos (add_pos hx h.hp)
  have hG := H_pos (add_pos hx hg.hp)
  have he : vel (d.f p) (x t)=d.speed p p X v := by rw [←h.restore hy,h.vel_pos hx]
  rw [he] at hd
  have hz : HasDerivAt (d.Z ∘ x) (-a*X*v*H X p) t := by
    apply ((hasDerivAt_const t 1).div (hd.snd.add_const (1/d.w)) hy.ne').congr_deriv
    change (0*d.Y (x t)-1*(a*(H X p*v/X)))/(d.Y (x t))^2=_
    rw [show d.Y (x t)=1/X by simp [X,Z]]
    field_simp [hx.ne'];ring
  have hs (q : ℝ) (hq : 0<q) :
      HasDerivAt (fun t=>H (d.Z (x t)) q) (-a*X*v*H X p/(2*H X q)) t :=
    (hz.add_const q).sqrt (add_pos hx hq).ne'
  have ha : HasDerivAt (fun t=>(x t).1) (a*(d.speed p p X v).1) t := hd.fst
  have hv : HasDerivAt (d.V p ∘ x) (a*H X p*(d.F X+v*d.J X v p)) t := by
    apply (((ha.add_const d.w).sub hz).div (hs p h.hp) hH.ne').congr_deriv
    change ((a*(d.speed p p X v).1- -a*X*v*H X p)*H X p-d.U (x t)*(-a*X*v*H X p/(2*H X p)))/(H X p)^2=_
    rw [show d.U (x t)=v*H X p from (div_mul_cancel₀ _ hH.ne').symm]
    unfold speed;dsimp;field_simp [hH.ne'];ring
  apply ((((hv.mul (hs P hg.hp)).add hz).sub_const d.w).prodMk
    (((hasDerivAt_const t 1).div hz hx.ne').sub_const (1/d.w))).congr_deriv
  change (a*H X p*(d.F X+v*d.J X v p)*H X P+v*(-a*X*v*H X p/(2*H X P))+-a*X*v*H X p,
    (0*X-1*(-a*X*v*H X p))/X^2)=a • d.speed p P X v
  ext <;> simp [speed] <;> field_simp [hx.ne',hG.ne'] <;> ring

end Good
end Chambers.Skies.Drift