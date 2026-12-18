import CrowdBasis261

/-! Signs in the clockwise secant chart from the two
vertical offsets. The leading velocity on the horizontal
line and the sign of the angular cubic at the second
basis vector determine the two quadratic coefficients. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m n : Plane} {M : Matrix2} {t a b c μ : ℝ}

def fast (p : Raw) (t : ℝ) := t • reflect p.make

theorem ang_pos (h : Oval p) (ht : 0<t) (hy : 0<m.2) : 0<ang (fast p t) m := by
  have hh := mul_neg_of_neg_of_pos h.gap (sq_pos_of_pos hy)
  have hv : 0<(1-p.q)*m.1^2+p.B*m.1*m.2-p.C*m.2^2 := by
    apply pos_of_mul_pos_right (a:=4*(1-p.q)) _ (by linarith only [h.hi])
    linarith only [hh,sq_nonneg (2*(1-p.q)*m.1+p.B*m.2)]
  rw [show ang (fast p t) m=t*m.2*((1-p.q)*m.1^2+p.B*m.1*m.2-p.C*m.2^2) by
    simp [ang,hom,fast,reflect,Raw.make];ring]
  exact mul_pos (mul_pos ht hy) hv

theorem sec_sign (h : Oval p) (ht : 0<t) (hv : 0<M.1.2) (hw : 0<M.2.2) (hM : 0<determinant M)
    (k : Pushes M m (Double.secant a b c μ) (fast p t)) : b<0 ∧ c*M.1.2<M.2.2*μ := by
  constructor
  · have ha := k.angular (0,1)
    rw [show act M (0,1)=M.2 by simp [act],
      show ang (Double.secant a b c μ) (0,1)= -b by simp [ang,hom,Double.secant]] at ha
    exact neg_pos.mp (pos_of_mul_pos_right (ha ▸ ang_pos h ht hw) hM.le)
  let u : Plane := (M.2.2,-M.1.2)
  let w := hom (Double.secant a b c μ) u 0
  have he : act M u=(determinant M,0) := by ext <;> simp [act,determinant,wedge,u] <;> ring
  have hk : act M w=(t*p.q*(determinant M)^2,0) := by
    unfold w;rw [←k.boundary,he]
    ext <;> simp [hom,fast,reflect,Raw.make]
  have hj : determinant M*w.2= -M.1.2*(t*p.q*(determinant M)^2) := by
    have hh := act_wedge M (1,0) w
    rw [hk,show act M (1,0)=M.1 by simp [act]] at hh
    simpa [wedge] using hh.symm
  have hg := neg_of_mul_neg_right (hj.trans_lt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hv) (mul_pos (mul_pos ht h.lo) (sq_pos_of_pos hM)))) hM.le
  have hf : w.2=M.2.2^2+M.1.2*(c*M.1.2-M.2.2*μ) := by simp [w,hom,Double.secant,u];ring
  rw [hf] at hg
  exact sub_neg.mp (neg_of_mul_neg_right (by linarith only [hg,sq_nonneg M.2.2]) hv.le)

theorem sec_weak (h : Oval p) (hz : vel p.make m=0) (hd : 0<det p.make m) (hy : 0<m.2)
    (hf : vel p.make n=0) (hk : 0<det p.make n) (hw : n.2<0) (he : tr p.make m=0) :
    ∃(t a b c : ℝ) (M : Matrix2),0<t ∧ 1<a ∧ b<0 ∧
      (tr p.make n≤0 → c<0) ∧ 0<determinant M ∧ act M (1,0)+flipY m=flipY n ∧
        Pushes M (flipY m) (Double.secant a b c (t*tr p.make n)) (fast p t) := by
  let t := (Real.sqrt (det p.make m))⁻¹
  have ht := inv_pos.mpr (Real.sqrt_pos.mpr hd)
  let f := fast p t
  let u := flipY m
  let v := flipY n
  have hzero (z : Plane) (hh : vel p.make z=0) : vel f (flipY z)=0 := by
    rw [show f=t • reflect p.make from rfl,vel,smul_hom,reflect_hom,show hom p.make z 1=0 from hh]
    simp [flipY]
  have htr (z : Plane) : tr f (flipY z)=t*tr p.make z := by unfold f fast;rw [smul_tr,reflect_tr]
  have hdet (z : Plane) : det f (flipY z)=t^2*det p.make z := by unfold f fast;rw [smul_det,reflect_det]
  have he' : tr f u=0 := by rw [htr,he,mul_zero]
  have hd' : det f u=1 := by rw [hdet,show t=_ from rfl,inv_pow,Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']
  have hu : (jac f u).1.2<0 := by
    rw [show (jac f u).1.2= - (t*m.2) by simp [jac,f,u,fast,reflect,Raw.make,flipY]]
    exact neg_neg_of_pos (mul_pos ht hy)
  have hx : m.1<0 := by
    have hh := congrArg Prod.snd hz
    simp [vel,hom,Raw.make] at hh
    exact neg_of_mul_neg_left (show m.1*m.2<0 by linarith only [hh,h.offset]) hy.le
  have hx' : 0<n.1 := by
    have hh := congrArg Prod.snd hf
    simp [vel,hom,Raw.make] at hh
    exact pos_of_mul_neg_left (show n.1*n.2<0 by linarith only [hh,h.offset]) hw.le
  have hn : v≠u := fun hh => (hx.trans hx').ne' (show v.1=u.1 from congrArg Prod.fst hh)
  let M := columns f u v
  have hM := direct he' (hd'.symm ▸ zero_lt_one) hu hn
  obtain ⟨a,b,c,k⟩ := normalize (hzero m hz) (hzero n hf) he' hd' hu hn
  change Pushes M u (Double.secant a b c (tr f v)) f at k
  have hr : act M (1,0)+u=v := by ext <;> simp [M,columns,act]
  have ha := (k.eigenvalues (1,0)).2
  rw [hr,hdet,(Double.other ..).2.2] at ha
  have ha' := sub_pos.mp (ha ▸ mul_pos (sq_pos_of_pos ht) hk)
  have hv : 0<M.1.2 := sub_pos.mpr (neg_lt_neg (hw.trans hy))
  have hw' : 0<M.2.2 := by
    rw [show M.2.2=t*(m.2*(n.1-m.1)-m.1*(m.2-n.2)) by
      simp [M,columns,f,fast,reflect,u,v,flipY,jac,act,Raw.make];ring]
    exact mul_pos ht (sub_pos.mpr ((mul_neg_of_neg_of_pos hx (sub_pos.mpr (hw.trans hy))).trans
      (mul_pos hy (sub_pos.mpr (hx.trans hx')))))
  rw [htr] at k
  obtain ⟨hb,hc⟩ := sec_sign h ht hv hw' hM k
  exact ⟨t,a,b,c,M,ht,ha',hb,fun hh => neg_of_mul_neg_left (hc.trans_le
    (mul_nonpos_of_nonneg_of_nonpos hw'.le (mul_nonpos_of_nonneg_of_nonpos ht.le hh))) hv.le,hM,hr,k⟩
end Chambers.Fence.Crowd
