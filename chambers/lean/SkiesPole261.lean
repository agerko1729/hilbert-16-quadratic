import SkiesTiltLimit261

/-! Resolving the transverse pole by the weights (2,1,1)
on the abscissa, height and secant parameter. -/
open Set Function
noncomputable section
namespace Chambers.Skies.TiltStep
variable (r : Par)
def polar (b c x y s u z : ℝ) :=
  score r u z (line b c x y s) (-b*c*t r u z) (x*y+s^2) (x*t r u z)
def resolved (b c x y s e : ℝ) := polar r b c x y s (e^2*x-e*s) (y+e*s)
def H₀ (b x s : ℝ) := -D r*x-k r*p r*(2*b*s+b^2)+F r*s^2

theorem pole_id (b c x y s e : ℝ) :
    actual r 0 (e*b) (e*c) (e^2*x) y (e*s)=e^4*resolved r b c x y s e := by
  unfold resolved polar actual ordinary
  rw [show e^4=(e^2)^2 by ring,←scale]
  congr 1 <;> first | (unfold line;ring) | (unfold changeL;ring) | ring

theorem pole_form (hD : D r≠0) (hl : l r=1) (hm : m r=F r) (b x s : ℝ) :
    D r*resolved r b b x (-1) s 0=
    (k r-C r)*(H₀ r b x s)^2+(H₀ r b x s+k r*p r*b*(s+b))^2+k r*p r*F r*s^2*(s+b)^2 := by
  have he : E r=D r := by simp [E,D,pn,Fn,L,hl]
  have ha : a r= -1 := by unfold a;rw [he,hl,hm,←D];field_simp
  have ht : t r 0 (-1)=1 := by simp [t,ha]
  simp only [resolved,polar,score,P,inc,dt,pn,Fn,L,hl,hm,ha,j,he,
    zero_pow (by decide : 2≠0),zero_mul,mul_zero,sub_self,add_zero,one_mul,ht]
  field_simp
  unfold line H₀ D;ring

theorem pole_pos (hk : 1<k r) (hp : 0<p r) (hf : 0<F r) (hl : l r=1)
    (hc : C r=(k r+1)/2) (hm : m r=F r) {b x s : ℝ} (hb : 0≤b) (hs : 0≤s)
    (hn : Real.sqrt |x|+s+b=1) : 0<resolved r b b x (-1) s 0 := by
  have hK : 0<k r := zero_lt_one.trans hk
  have hD : 0<D r := add_pos (mul_pos hK hp) hf
  have hC : 0<k r-C r := by rw [hc];linarith only [hk]
  apply pos_of_mul_pos_right _ hD.le
  rw [pole_form _ hD.ne' hl hm]
  by_cases hh : H₀ r b x s=0
  · rw [hh,zero_add]
    rcases hb.eq_or_lt with hb|hb
    · rcases hs.eq_or_lt with hs|hs
      · rw [←hb,←hs] at hn hh
        simp [H₀,hD.ne'] at hh
        simp [hh] at hn
      positivity
    positivity
  positivity

end Chambers.Skies.TiltStep