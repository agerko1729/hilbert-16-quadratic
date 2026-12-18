import SecDerivative261

/-! On the punctured plane the direct angular change has
a nondegenerate derivative in a radial-tangential frame. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Map
open Chambers.Affine
variable {a b h : ℝ} {p q : Plane}

def dot (p q : Plane) := p.1*q.1+p.2*q.2

theorem angle_dot (hg : Gap a b h) (hp : p≠0) :
    dot (map a b h p) (fderiv ℝ (map a b h) p (perp p))=0 := by
  let x := fun t : ℝ => p+t • perp p
  have h₀ : x 0=p := by simp [x]
  have hd : HasDerivAt x (perp p) 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (perp p)).const_add p
  have he := (h₀.symm ▸ diff hg hp).hasFDerivAt.comp_hasDerivAt 0 hd
  have hi := (square_diff he).unique ((square_diff hd).congr_of_eventuallyEq
    (Eventually.of_forall fun t => square hg (x t)))
  simp only [comp_apply,h₀] at hi
  unfold dot perp at *
  linear_combination hi/2

theorem factor_axis (hg : Gap a b h) (hp : p≠0) (hy : p.2=0) :
    factor a b h p=L a b h p := by
  have hx : p.1≠0 := fun he => hp (Prod.ext he hy)
  have he := L_sq hg p
  have hv : V a b h p=3*a/(a+2*b) := by
    simp [V,Q,Affine.sq,hy];field_simp [(denom hg).ne'];ring
  rw [hv] at he
  unfold factor
  apply (div_eq_iff (mul_pos (mul_pos (denom hg) (sq_pos hp)) (L_pos hg p)).ne').mpr
  rw [eq_div_iff (denom hg).ne'] at he
  simp [D,Affine.sq,hy]
  linear_combination -p.1^2*he

theorem angle_y (hg : Gap a b h) (hp : p≠0) (hy : p.2=0) :
    (fderiv ℝ (map a b h) p (perp p)).2=p.1*L a b h p := by
  let x := fun t : ℝ => p+t • perp p
  have h₀ : x 0=p := by simp [x]
  have hd : HasDerivAt x (perp p) 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (perp p)).const_add p
  have he := ((h₀.symm ▸ diff hg hp).hasFDerivAt.comp_hasDerivAt 0 hd).snd
  have hn := (mul_pos (denom hg) (sq_pos hp)).ne'
  have hv := (V_pos hg p).ne'
  have hl : DifferentiableAt ℝ (L a b h) p := by
    unfold L
    apply DifferentiableAt.sqrt _ hv
    unfold V Q Affine.sq at *
    fun_prop (disch := assumption)
  have ht := (h₀.symm ▸ hl).hasFDerivAt.comp_hasDerivAt 0 hd
  have hd₂ : HasDerivAt (fun t => (x t).2) (perp p).2 0 := hd.snd
  have hi := HasDerivAt.unique he (hd₂.mul ht)
  simpa only [comp_apply,h₀,hy,zero_mul,add_zero,perp] using hi

theorem linear_turn (hg : Gap a b h) (hp : p≠0) :
    fderiv ℝ (map a b h) p (perp p)=factor a b h p • perp (map a b h p) := by
  let q := map a b h p
  let u := fderiv ℝ (map a b h) p (perp p)
  let c := factor a b h p
  have hd : 0<(a+2*b)*Affine.sq p := mul_pos (denom hg) (sq_pos hp)
  have hc : c*((a+2*b)*Affine.sq p*L a b h p)=3*D a b h p :=
    div_mul_cancel₀ _ (mul_pos hd (L_pos hg p)).ne'
  have hx : u.1= -c*q.2 := by
    apply mul_right_cancel₀ hd.ne'
    change u.1*((a+2*b)*Affine.sq p)= -c*(p.2*L a b h p)*((a+2*b)*Affine.sq p)
    linear_combination angle_x hg hp+p.2*hc
  have hy : u.2=c*q.1 := by
    by_cases he : p.2=0
    · change (fderiv ℝ (map a b h) p (perp p)).2=factor a b h p*X a b h p
      rw [angle_y hg hp he,factor_axis hg hp he]
      simp [X,he,mul_comm]
    have hn : q.2≠0 := mul_ne_zero he (L_pos hg p).ne'
    have hv : q.1*u.1+q.2*u.2=0 := angle_dot hg hp
    rw [hx] at hv
    apply mul_left_cancel₀ hn
    linarith only [hv]
  change u=c • perp q
  exact Prod.ext (by simpa [perp] using hx) hy

theorem frame (hp : p≠0) (v : Plane) :
    v=(dot p v/Affine.sq p) • p+(wedge p v/Affine.sq p) • perp p := by
  ext <;> simp [dot,wedge,perp] <;> field_simp [(sq_pos hp).ne'] <;> unfold Affine.sq <;> ring

theorem linear (hg : Gap a b h) (hp : p≠0) (v : Plane) :
    fderiv ℝ (map a b h) p v=(dot p v/Affine.sq p) • (map a b h p)+
      (wedge p v/Affine.sq p*factor a b h p) • perp (map a b h p) := by
  nth_rw 1 [frame hp v]
  rw [map_add,map_smul,map_smul,linear_ray hg hp,linear_turn hg hp,smul_smul]

end Chambers.SecWeak.Map
