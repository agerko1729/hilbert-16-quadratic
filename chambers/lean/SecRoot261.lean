import SecWeak261

/-! The real angular root r and the definite factor
z²-xz+u are coordinates for the weak locus. The fourth
parameter is the radial coefficient v. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
variable {a b h d x u r v : ℝ} {f : Coeff}

def A (x u r v : ℝ) := v+1-u-x*r
def H (x u r : ℝ) := x+r-r*u
def E (x u r v : ℝ) := (x+r)*(1+v)+(3*v-u-x*r)*r*u
def form (x u r v : ℝ) := S (A x u r v) v (H x u r) (x+r)
def reached (f : Coeff) (x u r v : ℝ) := Hopf.approaches f (form x u r v)

theorem measure (x u r v : ℝ) :
    ell (A x u r v) v (H x u r) (x+r) = E x u r v := by unfold A H ell E;ring

theorem discriminant (x u r v : ℝ) :
    delta (form x u r v) = (x^2-4*u)*(r^2-x*r+u)^2 := by
  simp [form,S,delta,Binary.delta,A,H];ring

theorem angular (hx : x^2<4*u) (r v : ℝ) : delta (form x u r v)<0 := by
  have hh : 0<r^2-x*r+u := by nlinarith only [hx,sq_nonneg (2*r-x)]
  rw [discriminant];exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (sq_pos_of_pos hh)

structure Good (x u r v : ℝ) : Prop where
  ang : x^2<4*u
  trace : 0<x+r
  gap : Gap (A x u r v) v (H x u r)
  vol : 0<E x u r v

theorem Good.matched (h : Good x u r v) : Matched (A x u r v) v (H x u r) (x+r) :=
  ⟨h.gap,angular h.ang r v,h.trace,(measure ..).symm ▸ h.vol⟩

theorem Good.pos (h : Good x u r v) : 0<u := by linarith only [h.ang,sq_nonneg x]

theorem Matched.root (h₀ : Matched a b h d) :
    ∃ x u r, Good x u r b ∧ S a b h d=form x u r b := by
  obtain ⟨r,hr⟩ := Binary.real_root (a:=1) (b:= -d) (c:=1+b-a) (d:=h-d) one_ne_zero
  let x := d-r
  let u := 1+b-a-x*r
  have h₁ : d=x+r := by unfold x;ring
  have h₂ : a=A x u r b := by unfold A u;ring
  have h₃ : h=H x u r := by
    unfold H u x
    unfold Binary.cubic at hr
    linear_combination hr
  rw [h₁,h₂,h₃] at h₀ ⊢
  have he : delta (form x u r b)<0 := h₀.2.1
  rw [discriminant] at he
  have hA := neg_of_mul_neg_left he (sq_nonneg _)
  exact ⟨x,u,r,⟨sub_neg.mp hA,h₀.2.2.1,h₀.1,(measure ..) ▸ h₀.2.2.2⟩,rfl⟩

theorem along {X R V T : ℝ → ℝ} {s t : ℝ} (hs : s ≤ t)
    (hx : Continuous X) (hu : Continuous T) (hr : Continuous R) (hv : Continuous V)
    (h : ∀ y ∈ Icc s t, Good (X y) (T y) (R y) (V y)) :
    reached f (X s) (T s) (R s) (V s) ↔ reached f (X t) (T t) (R t) (V t) := by
  let G := fun y => form (X y) (T y) (R y) (V y)
  have hc : Continuous G := by unfold G form;apply continuousS <;> first | assumption | unfold A;fun_prop | unfold H;fun_prop | fun_prop
  have hW := (isPreconnected_Icc (a:=s) (b:=t)).image G hc.continuousOn
  have hm : ∀ g ∈ G '' Icc s t, vel g 0=0 ∧ tr g 0=0 ∧ Hopf.available g := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨(origin ..).1,(origin ..).2.1,(h y hy).matched.available⟩
  have h₁ := mem_image_of_mem G (show s ∈ Icc s t from ⟨le_rfl,hs⟩)
  have h₂ := mem_image_of_mem G (show t ∈ Icc s t from ⟨hs,le_rfl⟩)
  exact ⟨fun h => Hopf.approaches.wall h hW hm h₁ h₂,fun h => Hopf.approaches.wall h hW hm h₂ h₁⟩

end Chambers.SecWeak
