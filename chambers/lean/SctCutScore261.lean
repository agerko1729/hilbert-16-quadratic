import SctCutFar261

/-! Two independent quadratic residues in the
    averaged radial flux. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Dulac (V)
variable (e δ : ℝ)
abbrev Args := Plane×Plane×Plane×ℝ×ℝ
def heat (u w p : Plane) (X Y : ℝ) :=
  cut e (V w p)*X/(max δ (V u p))^2 - e*cut (e-1) (V w p)*Y/max δ (V u p)
def pathway (x : Args) (s : ℝ) := s^3*heat e δ x.1 x.2.1 (s • x.2.2.1) x.2.2.2.1 x.2.2.2.2
def total (x : Args) := ∫ s in (0:ℝ)..1,pathway e δ x s

variable {e δ} {u w p : Plane}
theorem path_cont (he : 1<e) (hd : 0<δ) : Continuous (uncurry (pathway e δ)) := by
  have h₁ : Continuous (fun v : Args×ℝ => (v.1.2.1,v.2 • v.1.2.2.1)) := by fun_prop
  have h₂ : Continuous (fun v : Args×ℝ => (v.1.1,v.2 • v.1.2.2.1)) := by fun_prop
  have hw := contV.comp h₁
  have hu := (continuous_const (y:=δ)).max (contV.comp h₂)
  have hz (v : Args × ℝ) : max δ (V v.1.1 (v.2 • v.1.2.2.1))≠0 := (hd.trans_le (le_max_left ..)).ne'
  have h₃ : Continuous (fun v : Args×ℝ=>v.1.2.2.2.1) := by fun_prop
  have h₄ : Continuous (fun v : Args×ℝ=>v.1.2.2.2.2) := by fun_prop
  exact (continuous_snd.pow 3).mul
    (((((cut_cont (zero_lt_one.trans he).le).comp hw).mul h₃).div (hu.pow 2) (fun z=>pow_ne_zero _ (hz z))).sub
    (((continuous_const.mul ((cut_cont (sub_nonneg.mpr he.le)).comp hw)).mul h₄).div hu hz))

theorem cont_path (he : 1<e) (hd : 0<δ) (x : Args) : Continuous (pathway e δ x) :=
  (path_cont he hd).comp ((continuous_const (y:=x)).prodMk continuous_id)

theorem cont_total (he : 1<e) (hd : 0<δ) : Continuous (total e δ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (path_cont he hd) 0 1

theorem total_split (he : 1<e) (hd : 0<δ) (s t a b c d : ℝ) :
    total e δ (u,w,p,s*a+t*c,s*b+t*d)=s*total e δ (u,w,p,a,b)+t*total e δ (u,w,p,c,d) := by
  have hi (s a b : ℝ) : IntervalIntegrable (fun z=>s*pathway e δ (u,w,p,a,b) z) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (cont_path he hd _)).intervalIntegrable _ _
  unfold total
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add (hi s a b) (hi t c d)]
  apply intervalIntegral.integral_congr
  intro z _
  unfold pathway heat;ring

theorem value_ray (u p : Plane) (s : ℝ) : V u (s • p)=(1-s)+s*V u p := by
  simp [V,Angle.along];ring

theorem value_ge (hd : δ≤1) (hu : δ≤V u p) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : δ≤V u (s • p) := by
  rw [value_ray];linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_left hu hs.1]

theorem total_pos (he : 1<e) (hd : 0<δ) (hd' : δ≤1) (hu : δ≤V u p) (hw : 0≤V w p)
    {X Y : ℝ} (ht : e*Y<X) (hs : e*Y*V u p≤X*V w p) : 0<total e δ (u,w,p,X,Y) := by
  have h (s : ℝ) (ht' : s∈Icc (0:ℝ) 1) :
      0≤pathway e δ (u,w,p,X,Y) s ∧ (s∈Ioo (0:ℝ) 1 → 0<pathway e δ (u,w,p,X,Y) s) := by
    let U:=V u (s • p)
    let W:=V w (s • p)
    have hv : δ≤U := value_ge hd' hu ht'
    have hn := hd.trans_le hv
    have hre : pathway e δ (u,w,p,X,Y) s=s^3*cut (e-1) W*(W*X-U*e*Y)/U^2 := by
      change s^3*(cut e W*X/(max δ U)^2-e*cut (e-1) W*Y/max δ U)=_
      rw [max_eq_right hv,←cut_id he];field_simp
    have hh : (1-s)*(X-e*Y)≤W*X-U*e*Y := by
      unfold W U;rw [value_ray,value_ray]
      linarith only [mul_le_mul_of_nonneg_left hs ht'.1]
    have hcut : 0≤cut (e-1) W := Real.rpow_nonneg (le_max_right ..) _
    rw [hre]
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht'.1 _) hcut)
      ((mul_nonneg (sub_nonneg.mpr ht'.2) (sub_nonneg.mpr ht.le)).trans hh)) (sq_nonneg _),?_⟩
    intro hk
    have hpos : 0<W := by unfold W;rw [value_ray];exact add_pos_of_pos_of_nonneg (sub_pos.mpr hk.2) (mul_nonneg hk.1.le hw)
    have hpow : 0<cut (e-1) W := Real.rpow_pos_of_pos (hpos.trans_le (le_max_left ..)) _
    exact div_pos (mul_pos (mul_pos (pow_pos hk.1 _) hpow)
      ((mul_pos (sub_pos.mpr hk.2) (sub_pos.mpr ht)).trans_le hh)) (pow_pos hn _)
  exact intervalIntegral.integral_pos zero_lt_one (cont_path he hd _).continuousOn
    (fun s hs=>(h s ⟨hs.1.le,hs.2⟩).1) ⟨1/2,by norm_num,(h _ (by norm_num)).2 (by norm_num)⟩

end Chambers.Sct.Cut