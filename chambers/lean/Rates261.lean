import Jac261
import Track261
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Polynomial derivatives in the compactification. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Lyap

theorem dot_pos {u : Space} (h : u ≠ 0) : 0 < dot u u := by
  rcases u with ⟨⟨a,b⟩,c⟩
  change 0 < a*a + b*b + c*c
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := by intro h'; exact h (by simp [ha,hb,h'])
      nlinarith only [sq_pos_of_ne_zero hc,sq_nonneg a,sq_nonneg b]
    · nlinarith only [sq_pos_of_ne_zero hb,sq_nonneg a,sq_nonneg c]
  · nlinarith only [sq_pos_of_ne_zero ha,sq_nonneg b,sq_nonneg c]

theorem dot_add (a b c : Space) : dot (a+b) c = dot a c + dot b c := by
  simp [dot]; ring

theorem dot_sub (a b c : Space) : dot (a-b) c = dot a c - dot b c := by
  simp [dot]; ring

theorem dot_scale (r s : ℝ) (a b : Space) :
    dot (r • a) (s • b) = r*s*dot a b := by simp [dot]; ring

theorem dot_smul (r : ℝ) (a b : Space) :
    dot (r • a) b = r*dot a b := by simpa using dot_scale r 1 a b

theorem Xrate {z : ℝ → Space} {t : ℝ} {u : Space} (h : HasDerivAt z u t) :
    HasDerivAt (fun s => (z s).1.1) u.1.1 t := by
  simpa using h.hasFDerivAt.fst.fst.hasDerivAt

theorem Yrate {z : ℝ → Space} {t : ℝ} {u : Space} (h : HasDerivAt z u t) :
    HasDerivAt (fun s => (z s).1.2) u.1.2 t := by
  simpa using h.hasFDerivAt.fst.snd.hasDerivAt

theorem Wrate {z : ℝ → Space} {t : ℝ} {u : Space} (h : HasDerivAt z u t) :
    HasDerivAt (fun s => (z s).2) u.2 t := by
  simpa using h.hasFDerivAt.snd.hasDerivAt

theorem dot_rate {z w : ℝ → Space} {t : ℝ} {u v : Space}
    (h : HasDerivAt z u t) (k : HasDerivAt w v t) :
    HasDerivAt (fun s => dot (z s) (w s)) (dot u (w t) + dot (z t) v) t := by
  have h₁ := (Xrate h).mul (Xrate k)
  have h₂ := (Yrate h).mul (Yrate k)
  have h₃ := (Wrate h).mul (Wrate k)
  convert! (h₁.add h₂).add h₃ using 1
  unfold dot
  ring

private theorem part_rate {z : ℝ → Space} {t : ℝ} {u : Space} (h : HasDerivAt z u t)
    (a b c d e k : ℝ) :
    HasDerivAt (fun t => a*(z t).2^2 + b*(z t).1.1*(z t).2 + c*(z t).1.2*(z t).2 +
        d*(z t).1.1^2 + e*(z t).1.1*(z t).1.2 + k*(z t).1.2^2)
      ((b*(z t).2+2*d*(z t).1.1+e*(z t).1.2)*u.1.1 +
       (c*(z t).2+e*(z t).1.1+2*k*(z t).1.2)*u.1.2 +
       (2*a*(z t).2+b*(z t).1.1+c*(z t).1.2)*u.2) t := by
  have X := Xrate h
  have Y := Yrate h
  have W := Wrate h
  have D := (((W.pow 2).const_mul a).add ((X.const_mul b).mul W)).add ((Y.const_mul c).mul W)
  have E := (D.add ((X.pow 2).const_mul d)).add ((X.const_mul e).mul Y)
  convert! E.add ((Y.pow 2).const_mul k) using 1
  simp only [Nat.cast_ofNat]
  ring

theorem hom_rate (f : Coeff) {z : ℝ → Space} {t : ℝ} {u : Space} (h : HasDerivAt z u t) :
    HasDerivAt (fun s => hom f (z s).1 (z s).2) (homD f (z t) u) t :=
  (part_rate h (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)).prodMk
    (part_rate h (f 6) (f 7) (f 8) (f 9) (f 10) (f 11))

theorem radial_rate (f : Coeff) {z : ℝ → Space} {t : ℝ} {u : Space} (h : HasDerivAt z u t) :
    HasDerivAt (fun s => radial f (z s)) (radD f (z t) u) t := by
  have H := (hom_rate f h).prodMk (hasDerivAt_const t (0:ℝ))
  have X := (Xrate h).mul (Xrate H)
  have Y := (Yrate h).mul (Yrate H)
  convert! X.add Y using 1
  simp only [radD]
  ring

theorem compact_rate (f : Coeff) {z : ℝ → Space} {t : ℝ} {u : Space} (h : HasDerivAt z u t) :
    HasDerivAt (fun s => compact f (z s)) (compactD f (z t) u) t := by
  have H := (hom_rate f h).prodMk (hasDerivAt_const t (0:ℝ))
  have V := (radial_rate f h).smul h
  convert! H.sub V using 1
  · funext s
    ext <;> simp [compact,neg_mul]
  · simp only [compactD]
    abel

theorem compact_smooth : ContDiff ℝ 1 (fun v : Coeff × Space => compact v.1 v.2) := by
  unfold compact radial hom
  fun_prop

theorem derivative_compact (f : Coeff) (z u : Space) :
    fderiv ℝ (compact f) z u = compactD f z u := by
  have h : Differentiable ℝ (compact f) := by unfold compact radial hom; fun_prop
  have hr := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
  have hh := (h z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr (by simp)
  simpa using hh.unique (compact_rate f hr)

end Chambers.Lyap
