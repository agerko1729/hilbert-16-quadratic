import SecWeak261

/-! Coordinates for transporting a radial barrier. The
horizontal coordinate on each semicircle is the integral
of the positive radial quadratic density. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Map
open Chambers.Affine
variable {a b h x y v : ℝ} {p : Plane}

def Q (a b h : ℝ) (p : Plane) := ((b-a)*p.1-h*p.2)/((a+2*b)*Affine.sq p)
def X (a b h : ℝ) (p : Plane) := p.1+p.2^2*Q a b h p
def V (a b h : ℝ) (p : Plane) := 1-2*p.1*Q a b h p-p.2^2*Q a b h p^2
def L (a b h : ℝ) (p : Plane) := Real.sqrt (V a b h p)
def map (a b h : ℝ) (p : Plane) : Plane := (X a b h p,p.2*L a b h p)

def arc (v x : ℝ) : Plane := (x,Real.sqrt (v^2-x^2))
def profile (a b h v x : ℝ) :=
  ((a-b)*x^3+3*b*x*v^2-h*(Real.sqrt (v^2-x^2))^3)/((a+2*b)*v^2)

theorem denom (hg : Gap a b h) : 0<a+2*b := by linarith only [hg.1,hg.bpos]

theorem xform (hg : Gap a b h) (hp : p≠0) :
    (a+2*b)*Affine.sq p*X a b h p=(a-b)*p.1^3+3*b*p.1*Affine.sq p-h*p.2^3 := by
  have he : (a+2*b)*Affine.sq p*Q a b h p=(b-a)*p.1-h*p.2 :=
    mul_div_cancel₀ _ (mul_pos (denom hg) (sq_pos hp)).ne'
  unfold X Affine.sq at *
  linear_combination p.2^2*he

theorem xwall (a b h : ℝ) (p : Plane) : X a b h p ^2+p.2^2*V a b h p=Affine.sq p := by
  unfold X V Affine.sq;ring

theorem mirror (a b h : ℝ) (p : Plane) :
    X a b h (-p)= -X a b h p ∧ V a b h (-p)=V a b h p := by
  have he : Q a b h (-p)= -Q a b h p := by simp [Q,Affine.sq];ring
  constructor <;> simp [X,V,he]
  ring

theorem map_neg (a b h : ℝ) (p : Plane) : map a b h (-p)= -map a b h p := by
  ext <;> simp [map,L,(mirror a b h p).1,(mirror a b h p).2]

theorem axis (a b h x : ℝ) : map a b h (x,0)=(x,0) := by simp [map,X]

theorem on_arc (h₀ : 0<v) (hx : x∈Icc (-v) v) : Affine.sq (arc v x)=v^2 ∧ arc v x≠0 := by
  have he : Affine.sq (arc v x)=v^2 := by
    unfold Affine.sq arc
    rw [Real.sq_sqrt (by nlinarith only [hx.1,hx.2] : 0≤v^2-x^2)]
    ring
  exact ⟨he,fun hn => by simp [hn,Affine.sq] at he;nlinarith only [he,h₀]⟩

theorem arc_spec (h₀ : 0<v) (hs : Affine.sq p=v^2) (hy : 0≤p.2) :
    p.1∈Icc (-v) v ∧ arc v p.1=p := by
  unfold Affine.sq at hs
  refine ⟨⟨by nlinarith only [hs,h₀,sq_nonneg p.2],by nlinarith only [hs,h₀,sq_nonneg p.2]⟩,?_⟩
  unfold arc;rw [show v^2-p.1^2=p.2^2 by linarith only [hs],Real.sqrt_sq hy]

theorem arc_eq (hg : Gap a b h) (hv : 0<v) (hx : x∈Icc (-v) v) :
    X a b h (arc v x)=profile a b h v x := by
  obtain ⟨he,hn⟩ := on_arc hv hx
  have hw := xform hg hn
  rw [he] at hw
  apply (eq_div_iff (mul_pos (denom hg) (sq_pos_of_pos hv)).ne').mpr
  exact (mul_comm _ _).trans hw

theorem profile_cont (a b h v : ℝ) : Continuous (profile a b h v) := by unfold profile;fun_prop

theorem profile_diff (_hv : 0<v) (hx : x∈Ioo (-v) v) :
    HasDerivAt (profile a b h v) (3*D a b h (arc v x)/((a+2*b)*v^2)) x := by
  have hp : 0<v^2-x^2 := by nlinarith only [hx.1,hx.2]
  have hz := Real.sqrt_pos.mpr hp
  have hy := (((hasDerivAt_id' x).pow 2).const_sub (v^2)).sqrt hp.ne'
  have h₁ := ((hasDerivAt_id' x).pow 3).const_mul (a-b)
  have h₂ := ((hasDerivAt_id' x).const_mul (3*b)).mul_const (v^2)
  have h₃ := (hy.pow 3).const_mul h
  apply (((h₁.add h₂).sub h₃).div_const _).congr_deriv
  congr 1
  dsimp [D,arc]
  field_simp
  linear_combination -b*(Real.sq_sqrt hp.le)

theorem increasing (hg : Gap a b h) (hv : 0<v) : StrictMonoOn (profile a b h v) (Icc (-v) v) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (profile_cont ..).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(profile_diff hv hx).deriv]
  exact div_pos (mul_pos (by norm_num) (hg.pos (on_arc hv (Ioo_subset_Icc_self hx)).2))
    (mul_pos (denom hg) (sq_pos_of_pos hv))

theorem outer (hg : Gap a b h) (hv : 0<v) :
    profile a b h v (-v)= -v ∧ profile a b h v v=v := by
  have he : -v≤v := by linarith
  rw [←arc_eq hg hv ⟨le_rfl,he⟩,←arc_eq hg hv ⟨he,le_rfl⟩]
  simp [arc,X]

end Chambers.SecWeak.Map
