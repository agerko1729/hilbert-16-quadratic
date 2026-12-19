import AscendDunePair261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


variable {u : Site} {z : Space}
def Y (z : Space) := z.1.2
def X (z : Space) := z.1.1
def rate (u : Site) (z : Space) := u.N*X z+Y z+u.l*z.2-Chambers.radial u.emit z
def back (u : Site) (z : Space) := X z+u.M*Y z+u.e*z.2-Chambers.radial u.emit z
theorem rate_cont (u : Site) : Continuous (rate u) := by unfold rate X Y Chambers.radial hom;fun_prop
theorem back_cont (u : Site) : Continuous (back u) := by unfold back X Y Chambers.radial hom;fun_prop
theorem y_rate {v : ℝ→Space} (e : Trajectory u.emit v) (t : ℝ) :
    HasDerivAt (Y ∘ v) (rate u (v t)*Y (v t)+u.b*(v t).2^2) t :=
  (e.Y t).congr_deriv (by simp [compact,hom,Site.emit,rate,Y,X];ring)
theorem x_rate {v : ℝ→Space} (e : Trajectory u.emit v) (t : ℝ) :
    HasDerivAt (X ∘ v) (back u (v t)*X (v t)+u.a*(v t).2^2) t :=
  (e.X t).congr_deriv (by simp [compact,hom,Site.emit,back,Y,X];ring)
theorem axes_turn (h : Canvas u) (x y : ℝ) (hv : (u.N-1)*x=(u.M-1)*y) :
    Chambers.turn u.emit (x,y)= -(x^2+y^2)*(u.N-1)*x := by
  simp [Chambers.turn,Site.emit]
  linear_combination (2*x^2-y^2)*hv

theorem axes_saddle (h : Canvas u) (he : saddle u.emit z) (hz : z.2=0) : X z=0 ∨ Y z=0 := by
  by_contra! hh
  obtain ⟨⟨x,y⟩,t⟩ := z
  change t=0 at hz
  subst t
  change x≠0 ∧ y≠0 at hh
  let R := Chambers.radial u.emit ((x,y),0)
  have hX : x+u.M*y=R := by
    apply mul_left_cancel₀ hh.1
    have hk := congrArg X he.2.1
    change (hom u.emit (x,y) 0).1-R*x=0 at hk
    simp [hom,Site.emit] at hk
    linarith only [hk]
  have hY : u.N*x+y=R := by
    apply mul_left_cancel₀ hh.2
    have hk := congrArg Y he.2.1
    change (hom u.emit (x,y) 0).2-R*y=0 at hk
    simp [hom,Site.emit] at hk
    linarith only [hk]
  have hv : (u.N-1)*x=(u.M-1)*y := by linarith only [hX,hY]
  have hxy : 0<x*y := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr h.hor.le)
    rw [mul_left_comm,←hv]
    nlinarith only [mul_pos (sq_pos_of_ne_zero hh.1) (sub_pos.mpr h.ver)]
  have hx : 0<x*R := by rw [←hX];linarith only [sq_nonneg x,mul_pos h.pos hxy]
  have ht : 0<Chambers.turn u.emit (x,y)*R := (he.2.2.resolve_left (fun hh=>lt_irrefl _ hh.1)).2
  rw [axes_turn h x y hv] at ht
  linarith only [mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sub_nonneg.mpr h.ver.le)) hx.le,ht]

theorem north (h : z∈disk) (he : z.2=0) (hz : X z=0) :
    Chambers.radial u.emit z=Y z ∧ back u z=(u.M-1)*Y z := by
  have ht : z.1.2^2=1 := by simpa [he,show z.1.1=0 from hz] using h.1
  have ha : Chambers.radial u.emit z=Y z := by simp [Chambers.radial,hom,Site.emit,Y,he,show z.1.1=0 from hz,ht]
  exact ⟨ha,by rw [back,he,hz,ha];ring⟩
theorem rightward (h : z∈disk) (he : z.2=0) (hz : Y z=0) :
    Chambers.radial u.emit z=X z ∧ rate u z=(u.N-1)*X z := by
  have ht : z.1.1^2=1 := by simpa [he,show z.1.2=0 from hz] using h.1
  have ha : Chambers.radial u.emit z=X z := by simp [Chambers.radial,hom,Site.emit,X,he,show z.1.2=0 from hz,ht]
  exact ⟨ha,by rw [rate,he,hz,ha];ring⟩
end Chambers.Ascend.Dune
