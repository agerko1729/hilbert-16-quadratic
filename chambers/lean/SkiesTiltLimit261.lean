import SkiesTiltStep261

/-! Strict positivity at the ordinary limiting directions. -/
open Set Function
noncomputable section
namespace Chambers.Skies.TiltStep
variable {r : Par} {x y s u z : ℝ}

theorem H_ne (hd : 0<D r) (hx : 0<x) (hu : u=0) (hz : z≠0) : H r x s u z≠0 := by
  rw [H_id,hu,mul_zero,mul_zero,sub_zero,zero_add]
  exact mul_ne_zero hd.ne' (mul_ne_zero hx.ne' hz)

theorem west_pos (hk : 1<k r) (hp : 0<p r) (hf : 0<F r) (hl : 1≤l r)
    (hc : C r=1) (hm : m r=0) (hx : 0<x) (hd : u≠0 ∨ z≠0) : 0<base r x 1 u z := by
  have hK : 0<k r := zero_lt_one.trans hk
  have hL : 0<l r := zero_lt_one.trans_le hl
  have hD : 0<D r := add_pos (mul_pos hK hp) hf
  have hE : 0<E r := by unfold E pn Fn;rw [hm,mul_zero,add_zero];positivity
  apply pos_of_mul_pos_right _ hE.le
  rw [form _ hE.ne']
  have hi : pen r x 1=x := by simp [pen,hc,hm]
  rw [hi,hc]
  have he : 0<(H r x 1 u z-x*u)^2+p r*x*u^2 := by
    by_cases hu : u=0
    · have hv := H_ne (s:=1) hD hx hu (hd.resolve_left (not_not.mpr hu))
      simpa [hu] using sq_pos_of_ne_zero hv
    positivity
  unfold L
  linarith only [mul_pos (mul_pos hK hL) he]

theorem east_pos (hk : 1<k r) (hp : 0<p r) (hf : 0<F r) (hl : l r=1)
    (hc : C r=(k r+1)/2) (hm : m r=F r) (hx : 0≤x) (hs : 0≤s)
    (hg : 0<x ∨ 0<s ∧ u≠0) (hd : u≠0 ∨ z≠0) : 0<base r x s u z := by
  have hK : 0<k r := zero_lt_one.trans hk
  have hC : 0<C r := by rw [hc];positivity
  have hC' : k r<(C r)^2 := by rw [hc];linarith only [sq_pos_of_pos (sub_pos.mpr hk)]
  have hD : 0<D r := add_pos (mul_pos hK hp) hf
  have hE : 0<E r := by simpa [E,D,pn,Fn,L,hl] using hD
  apply pos_of_mul_pos_right _ hE.le
  rw [form _ hE.ne',show k r+1-C r=C r by rw [hc];ring]
  simp only [pen,L,hl,hm,sub_self,zero_mul,one_mul,sub_zero]
  by_cases hu : u=0
  · have hy : 0<x := hg.resolve_right (fun h=>h.2 hu)
    have hh := H_ne (s:=s) hD hy hu (hd.resolve_left (not_not.mpr hu))
    rw [hu] at hh ⊢
    linarith only [mul_pos hC (sq_pos_of_ne_zero hh)]
  apply pos_of_mul_pos_right _ hC.le
  have he : 0<((C r)^2-k r)*x^2+C r*p r*F r*s^2 := by
    have hh := sub_pos.mpr hC'
    rcases hg with hv|⟨hv,_⟩ <;> positivity
  have hb : 0≤C r*x*s*(F r+C r*p r) := by positivity
  linarith only [sq_nonneg (C r*H r x s u z-k r*x*u),
    mul_pos (mul_pos hK (add_pos_of_pos_of_nonneg he hb)) (sq_pos_of_ne_zero hu)]

def line (b c x y s : ℝ) := x+(b+c)*s-b*c*y
def changeL (r : Par) (n b c x y s : ℝ) :=
  n*(b+c)*s-n*(2+L r*n)*b*c*y-(1+L r*n)^2*b*c*t r (x-s) (y+s)
def ordinary (r : Par) (n b c x y s u z : ℝ) :=
  score r u z (line b c x y s) (changeL r n b c x y s) (x*z-s*u) (x*t r u z)
def actual (r : Par) (n b c x y s : ℝ) := ordinary r n b c x y s (x-s) (y+s)

theorem line_diff (r : Par) (n b c x y s : ℝ) :
    line ((1+L r*n)*b) ((1+L r*n)*c) x (y+L r*t r (x-s) (y+s)) s =
    line b c x y s+L r*changeL r n b c x y s := by unfold line changeL;ring
theorem limit (r : Par) (n x y s u z : ℝ) : ordinary r n 0 0 x y s u z=base r x s u z := by
  simp [ordinary,line,changeL,base]

theorem extend (r : Par) (n b c x y s u z e : ℝ) :
    ordinary r n b c x y s (e*u) (e*z)=e^2*ordinary r n b c x y s u z := by
  unfold ordinary
  rw [←stretch];congr 1 <;> first | (unfold t;ring) | ring

theorem linear (r : Par) (n b c x y s u z e : ℝ) :
    ordinary r n b c (e*x) (e*y) (e*s) u z=e^2*ordinary r n b c x y s u z := by
  unfold ordinary
  rw [←scale];congr 1 <;> first | (unfold changeL t;ring) | (unfold line;ring) | ring

theorem homogeneous (r : Par) (n b c x y s e : ℝ) :
    actual r n b c (e*x) (e*y) (e*s)=e^4*actual r n b c x y s := by
  unfold actual
  rw [←mul_sub,←mul_add,extend,linear];ring
end Chambers.Skies.TiltStep