import SctGlide261

/-! On the first-focus wall, exponential lower
    constraints for the finite gap, saddle trace,
    and weak coefficient are transverse. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Glide
variable {P : Base} {x : ℝ}

def flat (P : Base) (x : ℝ) := c P=(1+P.b)*x ∧ P.d=K P*x
def R (P : Base) := P.a+3*P.b
def Z (P : Base) (x : ℝ) := P.a-(P.a+2*P.b)*x^2

theorem make_flat (he : P.first=0) (hk : 0<K P) : flat P (P.d/K P) := by
  rw [ell] at he
  refine ⟨?_,(mul_div_cancel₀ _ hk.ne').symm⟩
  rw [←mul_div_assoc,eq_div_iff hk.ne'];linarith only [he]

theorem flat.h (hx : flat P x) : P.h=R P*x := by
  have hc:=hx.1;have hd:=hx.2;unfold c K R at *;linarith only [hc,hd]
theorem flat.H (hx : flat P x) : H P=(1+P.b)*K P*Z P x := by
  unfold Glide.H Z;rw [hx.1,hx.2];unfold K;ring
theorem flat.Y (hx : flat P x) : Y P=(K P)^2*Z P x := by
  unfold Glide.Y Z;rw [hx.1,hx.2];unfold K;ring
theorem flat.B (hx : flat P x) : B P=(K P)^2*(3*(P.a-1)-(P.a-3)*x^2) := by
  unfold Glide.B;rw [hx.1,hx.2];unfold K N;ring
theorem flat.DN (hx : flat P x) :
    DN P=2*(K P)^2*(3*P.a*(N P+5)+
      (2*P.a^2+18*P.a*P.b+3*P.a+18*P.b^2-9*P.b)*x^2) := by
  unfold Glide.DN u v Glide.B;rw [hx.1,hx.2];unfold K N;ring
set_option maxHeartbeats 1500000 in
theorem flat.DS (hx : flat P x) :
    DS P=6*(K P)^2*(2*P.a-1-(P.a-3)*x^2)*S P-
      2*P.a*(P.a+P.b)*N P*(K P)^2*x^2 := by
  unfold Glide.DS u v w t Glide.B S;rw [hx.1,hx.2,hx.h];unfold K N R;ring

def Signs (P : Base) := 0<K P ∧ 0<H P ∧ 0<Y P ∧ 0<B P ∧ B P<DN P ∧
   15*Y P<DN P ∧ DS P<DN P*S P ∧ 0<P.a-P.b-2-P.d+c P

theorem signs (h : 0≤N P) (ha : 0<P.a) (hs : 0<S P) (hd : P.d<0) (hf : P.first=0) : Signs P := by
  have hb : 0<P.b:=by unfold S at hs; nlinarith only [hs,ha,sq_nonneg P.h]
  have hh : 3*P.b+6≤P.a:=by unfold N at h;linarith only [h]
  have hk : 0<K P:=by unfold K;linarith only [hb,hh]
  let x:=P.d/K P
  have hx : flat P x:=make_flat hf hk
  have hn : x<0:=div_neg_of_neg_of_pos hd hk
  have hy : x^2<1/3:=by
    have he:=hs;unfold S at he;rw [hx.h] at he;unfold R at he
    by_contra! hv
    linarith only [he,mul_le_mul_of_nonneg_left hv (sq_nonneg (P.a+3*P.b)),sq_nonneg (P.a-3*P.b)]
  have hz : 0<Z P x:=by
    unfold Z;linarith only [mul_lt_mul_of_pos_left hy (show 0<P.a+2*P.b by positivity),hh,hb]
  have hZ : Z P x≤P.a:=by unfold Z;exact sub_le_self _ (by positivity)
  have hN : 30*P.a*(K P)^2≤DN P:=by
    have he : 0≤2*P.a^2+18*P.a*P.b+3*P.a+18*P.b^2-9*P.b:=by
      linarith only [hh,sq_nonneg P.a,sq_nonneg P.b,mul_pos ha hb]
    rw [hx.DN]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg (K P)) he) (sq_nonneg x),
      mul_nonneg (mul_nonneg ha.le (sq_nonneg (K P))) h]
  have hb₀ : 0<P.a-3 := by linarith only [hh,hb]
  have ht := mul_nonneg hb₀.le (sq_nonneg x)
  have hK := pow_pos hk 2
  have hmax : 15*P.a*K P^2<DN P:=by linarith only [hN,mul_pos ha hK]
  refine ⟨hk,by rw [hx.H];positivity,by rw [hx.Y];positivity,?_,?_,?_,?_,?_⟩
  · rw [hx.B]
    exact mul_pos hK (by linarith only [mul_lt_mul_of_pos_left hy hb₀,hb₀])
  · rw [hx.B];linarith only [mul_nonneg hK.le ht,hmax,hK,mul_pos ha hK]
  · rw [hx.Y];linarith only [mul_le_mul_of_nonneg_left hZ hK.le,hmax]
  · rw [hx.DS]
    have he : 0≤2*P.a*(P.a+P.b)*N P*(K P)^2*x^2:=by positivity
    linarith only [he,mul_nonneg (mul_nonneg hK.le ht) hs.le,mul_pos hK hs,
      mul_lt_mul_of_pos_right hmax hs,mul_pos (mul_pos ha hK) hs]
  rw [hx.1,hx.2]
  have hm : 1+P.b<K P:=by unfold K;linarith only [hb,hh]
  linarith only [hb,hh,mul_lt_mul_of_neg_right hm hn]

theorem open_signs : IsOpen {P | Signs P} := by
  have hk : Continuous K:=by unfold K Base.a Base.b;fun_prop
  have hh : Continuous H:=by unfold H c Base.a Base.b Base.d Base.h;fun_prop
  have hy : Continuous Y:=by unfold Y c Base.a Base.b Base.d Base.h;fun_prop
  have hb : Continuous B:=by unfold B N c Base.a Base.b Base.d Base.h;fun_prop
  have hn : Continuous DN:=by unfold DN u v N c Base.a Base.b Base.d Base.h;fun_prop
  have hs : Continuous DS:=by unfold DS u v t w N c Base.a Base.b Base.d Base.h;fun_prop
  have he : Continuous S:=by unfold S Base.a Base.b Base.h;fun_prop
  have hf : Continuous (fun P : Base=>P.a-P.b-2-P.d+c P):=by unfold c Base.a Base.b Base.h Base.d;fun_prop
  exact (isOpen_lt continuous_const hk).inter ((isOpen_lt continuous_const hh).inter
    ((isOpen_lt continuous_const hy).inter ((isOpen_lt continuous_const hb).inter ((isOpen_lt hb hn).inter
    ((isOpen_lt (continuous_const.mul hy) hn).inter ((isOpen_lt hs (hn.mul he)).inter (isOpen_lt continuous_const hf)))))))
end Chambers.Sct.Glide
