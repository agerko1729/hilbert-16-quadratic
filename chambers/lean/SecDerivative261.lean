import SecMap261

/-! The local angular derivative of the barrier coordinate
is a positive multiple of the radial quadratic. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Map
open Chambers.Affine
variable {a b h : ℝ} {p q : Plane}

def factor (a b h : ℝ) (p : Plane) := 3*D a b h p/((a+2*b)*Affine.sq p*L a b h p)

theorem factor_pos (hg : Gap a b h) (hp : p≠0) : 0<factor a b h p :=
  div_pos (mul_pos (by norm_num) (hg.pos hp)) (mul_pos (mul_pos (denom hg) (sq_pos hp)) (L_pos hg p))

theorem smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b h : E → ℝ} {v : E → Plane} {x : E}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) (hh : ContDiffAt ℝ 1 h x)
    (hv : ContDiffAt ℝ 1 v x) (hg : Gap (a x) (b x) (h x)) (hn : v x≠0) :
    ContDiffAt ℝ 1 (fun y => map (a y) (b y) (h y) (v y)) x := by
  have h₁ : (a x+2*b x)*Affine.sq (v x)≠0 := (mul_pos (denom hg) (sq_pos hn)).ne'
  have h₂ : V (a x) (b x) (h x) (v x) ≠ 0 := (V_pos hg _).ne'
  have hq : ContDiffAt ℝ 1 (fun y => Q (a y) (b y) (h y) (v y)) x := by
    unfold Q Affine.sq at *;fun_prop (disch := assumption)
  have hv' : ContDiffAt ℝ 1 (fun y => V (a y) (b y) (h y) (v y)) x := by unfold V;fun_prop
  unfold map X L;fun_prop (disch := assumption)

theorem diff (hg : Gap a b h) (hp : p≠0) : DifferentiableAt ℝ (map a b h) p :=
  (smooth contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id hg hp).differentiableAt one_ne_zero

theorem map_scale (_hg : Gap a b h) (r : ℝ) (p : Plane) :
    map a b h (r • p)=r • map a b h p := by
  by_cases hn : r=0
  · simp [hn,map_zero]
  by_cases hp : p=0
  · simp [hp,map_zero]
  have hh : Affine.sq (r • p)=r^2*Affine.sq p := by simp [Affine.sq];ring
  have hq : Q a b h (r • p)=Q a b h p/r := by
    unfold Q;rw [hh];simp;field_simp [(denom _hg).ne',(sq_pos hp).ne']
  have hv : V a b h (r • p)=V a b h p := by unfold V;rw [hq];simp;field_simp
  have hl : L a b h (r • p)=L a b h p := by rw [L,L,hv]
  ext <;> simp [map,X,hq,hl] <;> field_simp

theorem linear_ray (hg : Gap a b h) (hp : p≠0) : fderiv ℝ (map a b h) p p=map a b h p := by
  have hd := (hasDerivAt_id' (1:ℝ)).smul_const p
  have ht : DifferentiableAt ℝ (map a b h) ((1:ℝ) • p) := by simpa using diff hg hp
  have he := ht.hasFDerivAt.comp_hasDerivAt 1 hd
  have heq : map a b h ∘ (fun t : ℝ => t • p)=(fun t : ℝ => t • map a b h p) :=
    funext (fun t => map_scale hg t p)
  rw [heq] at he
  simpa using he.unique ((hasDerivAt_id' (1:ℝ)).smul_const (map a b h p))

theorem square_diff {u : ℝ → Plane} {t : ℝ} (hu : HasDerivAt u q t) :
    HasDerivAt (Affine.sq ∘ u) (2*(u t).1*q.1+2*(u t).2*q.2) t := by
  have h₁ : HasDerivAt (fun t => (u t).1) q.1 t := hu.fst
  have h₂ : HasDerivAt (fun t => (u t).2) q.2 t := hu.snd
  exact ((h₁.pow 2).add (h₂.pow 2)).congr_deriv (by ring)

theorem angle_x (hg : Gap a b h) (hp : p≠0) :
    (fderiv ℝ (map a b h) p (perp p)).1* ((a+2*b)*Affine.sq p)= -3*p.2*D a b h p := by
  let x := fun t : ℝ => p+t • perp p
  have h₀ : x 0=p := by simp [x]
  have hd : HasDerivAt x (perp p) 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (perp p)).const_add p
  have hsq : HasDerivAt (Affine.sq ∘ x) 0 0 := by
    apply (square_diff hd).congr_deriv;rw [h₀];unfold perp;ring
  have he := ((h₀.symm ▸ diff hg hp).hasFDerivAt.comp_hasDerivAt 0 hd).fst
  have hf := (hsq.const_mul (a+2*b)).mul he
  have hd₁ : HasDerivAt (fun t => (x t).1) (perp p).1 0 := hd.fst
  have hd₂ : HasDerivAt (fun t => (x t).2) (perp p).2 0 := hd.snd
  have h₁ := (hd₁.pow 3).const_mul (a-b)
  have h₂ := (hd₁.const_mul (3*b)).mul hsq
  have h₃ := (hd₂.pow 3).const_mul h
  have hj := (h₁.add h₂).sub h₃
  have hn (t : ℝ) : (a+2*b)*Affine.sq (x t)*X a b h (x t)=
      (a-b)*(x t).1^3+3*b*(x t).1*Affine.sq (x t)-h*(x t).2^3 := by
    by_cases hp : x t=0
    · simp [hp,Affine.sq]
    exact xform hg hp
  have hi := hf.unique (hj.congr_of_eventuallyEq (Eventually.of_forall hn))
  simp only [comp_apply,h₀,zero_mul,mul_zero,zero_add,add_zero] at hi
  unfold perp Affine.sq D at *
  linear_combination hi

end Chambers.SecWeak.Map
