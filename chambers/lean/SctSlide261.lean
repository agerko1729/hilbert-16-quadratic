import SctLoose261

/-! At a collision of the two negative directions, w, k
    and the shifted trace give a path towards z = 0. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
variable (P : Base)
def m := (1+P.z^2)*(P.d-2*P.z)-P.z*(P.k-P.w)
def make (w k z s : ℝ) : Base :=
  (((1+k-s*z,w+z^2+s*z),(s+2*z+z*(k-w-s*z),s+2*z)),z)
def boardZ (w k z m : ℝ) := make w k z ((m+z*(k-w))/(1+z^2))
def shrunken (t : ℝ) := P.m*(1+P.k+(t*P.z)^2)/(1+P.k+P.z^2)
def slide (t : ℝ) := boardZ P.w P.k (t*P.z) (P.shrunken t)

theorem built (w k z s : ℝ) :
    let Q:=make w k z s
    Q.w=w ∧ Q.k=k ∧ Q.cubic Q.z=0 ∧ 4*Q.a*Q.b-Q.h^2=4*w*(1+k+z^2)-((1+z^2)*s-z*(k-w))^2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [make,Base.w,Base.k,Base.z,a,b,d,h,cubic] <;>ring
theorem boarded (w k z m : ℝ) :
    let Q:=boardZ w k z m
    Q.w=w ∧ Q.k=k ∧ Q.cubic Q.z=0 ∧ 4*Q.a*Q.b-Q.h^2=4*w*(1+k+z^2)-m^2 := by
  have he := built w k z ((m+z*(k-w))/(1+z^2))
  have hu : (1+z^2)*((m+z*(k-w))/(1+z^2))-z*(k-w)=m := by field_simp;ring
  rw [hu] at he;exact he
theorem rebuild (he : P.cubic P.z=0) : boardZ P.w P.k P.z P.m=P := by
  obtain ⟨hw,hk,hz,_⟩ := boarded P.w P.k P.z P.m
  apply coordinates hz he rfl _ hw hk
  change (P.m+P.z*(P.k-P.w))/(1+P.z^2)+2*P.z=P.d
  unfold m;field_simp;ring
theorem slide_one (he : P.cubic P.z=0) (hk : 0<P.k) : P.slide 1=P := by
  rw [slide,shrunken,one_mul,mul_div_cancel_right₀ _ (by positivity),P.rebuild he]
theorem moving (t : ℝ) : (P.slide t).w=P.w ∧ (P.slide t).k=P.k ∧ (P.slide t).cubic (P.slide t).z=0 :=
  ⟨(boarded ..).1,(boarded ..).2.1,(boarded ..).2.2.1⟩
theorem cont_slide (t : ℝ) (hk : 0<P.k) : ContinuousAt (fun r : Base×ℝ=>r.1.slide r.2) (P,t) := by
  have ht : 1+P.k+P.z^2≠0 := by positivity
  have hz : 1+(t*P.z)^2≠0 := by positivity
  unfold slide boardZ shrunken make m k w z d a b at *
  fun_prop (disch:=assumption)
theorem sliding (hk : 0<P.k) : Continuous P.slide :=
  continuous_iff_continuousAt.mpr fun t => (P.cont_slide t hk).comp (continuousAt_const.prodMk continuousAt_id)

def Stable := SecWeak.Gap P.a P.b (-P.h) ∧ P.d<0 ∧ P.first<0 ∧ 0<P.w ∧ P.k<2*P.w
theorem open_stable : IsOpen {P : Base | P.Stable} := by
  have hv : Continuous (fun P : Base => 4*P.a*P.b) := by unfold a b;fun_prop
  have hh : Continuous (fun P : Base => (-P.h)^2) := by unfold h;fun_prop
  have hw : Continuous w := by unfold w d z b;fun_prop
  have hk : Continuous k := by unfold k a z d;fun_prop
  exact ((isOpen_lt continuous_const (show Continuous a by unfold a;fun_prop)).inter (isOpen_lt hh hv)).inter
    ((isOpen_lt (show Continuous d by unfold d;fun_prop) continuous_const).inter
      ((isOpen_lt cont_first continuous_const).inter
      ((isOpen_lt continuous_const hw).inter (isOpen_lt hk (continuous_const.mul hw)))))

variable {P} {t u z y : ℝ}
theorem wall_stable (hw : 0<u) (hz : z≤0) (hy : y<0) (hg : y^2<4*u*(1+u+z^2)) :
    (boardZ u u z y).Stable := by
  let Q := boardZ u u z y
  let s := y/(1+z^2)
  have he : Q=make u u z s := by simp [Q,boardZ,s]
  have hs : s<0 := div_neg_of_neg_of_pos hy (by positivity)
  obtain ⟨h₁,h₂,_,h₃⟩ := boarded u u z y
  have hb : 0<Q.b := by
    rw [he];change 0<u+z^2+s*z
    linarith only [mul_nonneg_of_nonpos_of_nonpos hs.le hz,sq_nonneg z,hw]
  have hd : Q.d<0 := by rw [he];change s+2*z<0;linarith only [hs,hz]
  have hG : (-Q.h)^2<4*Q.a*Q.b := by change 4*Q.a*Q.b-Q.h^2=_ at h₃;linarith only [h₃,hg]
  have ha : 0<Q.a := pos_of_mul_pos_left (show 0<Q.a*Q.b by linarith only [hG,sq_nonneg Q.h]) hb.le
  change Q.Stable
  refine ⟨⟨ha,hG⟩,hd,?_,hw.trans_eq h₁.symm,by change Q.w=u at h₁;change Q.k=u at h₂;linarith only [hw,h₁,h₂]⟩
  have hv : 0<Q.a+2*Q.b-1 := by
    rw [he];change 0<1+u-s*z+2*(u+z^2+s*z)-1
    linarith only [hw,mul_nonneg_of_nonpos_of_nonpos hs.le hz,sq_nonneg z]
  have he' : Q.d≤Q.h := by
    rw [he];change s+2*z≤s+2*z+z*(u-u-s*z)
    linarith only [mul_nonpos_of_nonpos_of_nonneg hs.le (sq_nonneg z)]
  unfold first SecWeak.ell
  linarith only [mul_le_mul_of_nonneg_left he' hv.le,mul_neg_of_pos_of_neg (show 0<1+Q.b by linarith only [hb]) hd]

theorem scale_limit {x y d : ℝ} (he : 0<y) (hk : y≤x) (h : d^2<u*x) : (d*y/x)^2<u*y := by
  rw [div_pow,div_lt_iff₀ (sq_pos_of_pos (he.trans_le hk))]
  have hu := pos_of_mul_pos_left ((sq_nonneg d).trans_lt h) (he.trans_le hk).le
  linarith only [mul_lt_mul_of_pos_right h (sq_pos_of_pos he),
    mul_le_mul_of_nonneg_left hk (mul_nonneg (mul_nonneg hu.le (he.trans_le hk).le) he.le)]

theorem endpoint (hg : SecWeak.Gap P.a P.b (-P.h)) (hc : P.cubic P.z=0)
    (he : P.k=P.w) (hz : P.z≤0) (hd : P.d<3*P.z) (ht : t∈Icc (0:ℝ) 1) :
    (P.slide t).Stable := by
  have hh := (boarded P.w P.k P.z P.m).2.2.2
  rw [P.rebuild hc,he] at hh
  have hw : 0<P.w := by
    have hv := hg.pos (p:=(P.z,1)) (by simp)
    have hi : SecWeak.D P.a P.b (-P.h) (P.z,1)=(1+P.z^2)*P.w := by
      unfold cubic at hc
      unfold SecWeak.D w;linear_combination -P.z*hc
    exact pos_of_mul_pos_right (hi ▸ hv) (by positivity)
  have hm : P.m<0 := by
    rw [m,he,sub_self,mul_zero,sub_zero]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith only [hd,hz])
  have hp : 0<1+P.w+(t*P.z)^2 := by positivity
  have hle : 1+P.w+(t*P.z)^2≤1+P.w+P.z^2 := by
    rw [mul_pow];linarith only [mul_le_mul_of_nonneg_right (show t^2≤1 by nlinarith only [ht.1,ht.2]) (sq_nonneg P.z)]
  rw [slide,shrunken,he]
  exact wall_stable hw (mul_nonpos_of_nonneg_of_nonpos ht.1 hz)
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hm hp) (hp.trans_le hle))
    (scale_limit hp hle (by linarith only [hg.2,hh]))

end Chambers.Sct.Base
