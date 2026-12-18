import TripleSecant261

/-! The trace of a third equilibrium when the secant
through the first two is an invariant line. -/
open Set
noncomputable section
namespace Chambers.Chart.Tilt
open Chambers.Affine AlignTrio
variable {f : Coeff} {p q z : Plane}

theorem third (h : Rect f) (hp : vel f p=0) (hq : vel f q=0) (hz : vel f z=0)
    (hy : q.2≠p.2) (ha : ang f (q-p)=0) (hn : z.1≠p.1) (hm : z.1≠q.1) :
    z.1*tr f z=(f 3+1)*z.1^2-f 3*(p.1+q.1)*z.1+(f 3-1)*p.1*q.1 := by
  let m := (q.1-p.1)/(q.2-p.2)
  let n := p.1+q.1
  have hu : m*(q.2-p.2)=q.1-p.1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hy)
  have hv : m*p.2= -q.1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hy)
    linear_combination p.2*hu+h.xy hq-h.xy hp
  have hw : m*q.2= -p.1 := by linarith only [hu,hv]
  have hx : m*z.1*z.2= -p.1*q.1 := by
    linear_combination m*(h.xy hz)-m*(h.xy hp)+p.1*hv
  have hz' : z.1-m*z.2-n≠0 := by
    intro he
    apply mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hm)
    unfold n at he
    linear_combination z.1*he+hx
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hQ : f 3*m^2+(f 4-m)*m+f 5=0 := by
    simp [ang,hom,h3,h4,h5,←hu] at ha
    apply (mul_eq_zero.mp (show (q.2-p.2)^3*(f 3*m^2+(f 4-m)*m+f 5)=0 by
      linear_combination -ha)).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hy))
  let B := fun v : Plane => f 3*(v.1+m*v.2+n)+(f 4-m)*v.2+f 1
  let b := 2*f 3*m*n+(f 4-m)*n+f 1*m+f 2
  let c := f 3*n^2+f 1*n+f 0-m*f 6
  have he (v : Plane) (h : vel f v=0) : (v.1-m*v.2-n)*B v+b*v.2+c=0 := by
    have hA := congrArg Prod.fst h
    have hB := congrArg Prod.snd h
    simp [vel,hom,h1,h2,h3,h4,h5] at hA hB
    unfold B b c
    linear_combination hA-m*hB-v.2^2*hQ
  have ep := he p hp
  have eq := he q hq
  rw [show p.1-m*p.2-n=0 by unfold n;linarith only [hv],zero_mul,zero_add] at ep
  rw [show q.1-m*q.2-n=0 by unfold n;linarith only [hw],zero_mul,zero_add] at eq
  have hb : b=0 := (mul_eq_zero.mp (show b*(q.2-p.2)=0 by linarith only [ep,eq])).resolve_right (sub_ne_zero.mpr hy)
  have hc : c=0 := by simpa only [hb,zero_mul,zero_add] using ep
  have hh := he z hz
  rw [hb,hc,zero_mul,add_zero,add_zero] at hh
  have ht := (mul_eq_zero.mp hh).resolve_left hz'
  unfold B n at ht
  simp [tr,h2,h4,h5]
  linear_combination z.1*ht+(1-f 3)*hx

theorem opposite (h : Secant f p q) (hz : Secant f z q) (hk : 1<f 3) (hc : Correct f z q)
    (hs : z.1<q.1) (ht : q.1<p.1) : ang f (q-p)*ang f (q-z)<0 := by
  obtain ⟨hz',hq,hu⟩ := hz.reverse hs hc
  have hp := hq.trans ht
  let t := short f p q
  let g := move f t
  obtain ⟨hm,ha⟩ := h.matched ht
  have hfg := form h.form t
  have he : move f t 3 = f 3 := by rw [spec h.form.1]; rfl
  have h₁ := third hfg.1 hm.1.1 hm.2.1 ((fixed f t).symm.subset hc.1.1)
    h.ny ha (hs.trans ht).ne hs.ne
  have h₂ : 0 < z.1*tr g z := by
    rw [h₁,he]
    exact add_pos (sub_pos.mpr ((mul_neg_of_pos_of_neg (mul_pos (zero_lt_one.trans hk) (add_pos hp hq)) hz').trans
      (mul_pos (by linarith) (sq_pos_of_ne_zero hz'.ne))))
      (mul_pos (mul_pos (sub_pos.mpr hk) hp) hq)
  have h₃ := neg_of_mul_pos_right h₂ hz'.le
  rw [rate h.form.1] at h₃
  have h₄ : t*z.2<0 := by linarith only [h₃,hc.1.2.2]
  have h₅ : 0<t*short f z q := by
    apply pos_of_mul_pos_left _ (sq_nonneg z.2)
    linarith only [mul_pos_of_neg_of_neg h₄ hu]
  rw [h.original,hz.original,mul_mul_mul_comm,mul_mul_mul_comm (short f p q)]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h₅ (mul_neg_of_neg_of_pos (sub_neg.mpr ht) (sub_pos.mpr hs)))
    (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ny)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz.ny)))

end Chambers.Chart.Tilt
