import PorticoSteer261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z w:Data} {s r:ℝ}
variable {A B D l k:ℝ}
def Arch (A l r:ℝ):=0<A ∧ l<r ∧ 0≤l*r ∧ 0<l+r+A*(l-r)^2
def middle (A l r:ℝ):=(A*(l+r)-1)/(l^2+r^2)
def wall (A l r:ℝ):=polynomial A l r (middle A l r)
lemma width (h:l<r):0<l^2+r^2:=by nlinarith only [sq_pos_of_pos (sub_pos.mpr h),sq_nonneg (l+r)]
lemma Split.breadth (h:Split u l r):2*(R u l*r^2-R u r*l^2)=(r-l)*(l+r+a u*(l-r)^2):=by
  unfold R;rw [h.b_eq];ring
lemma Split.arch (h:Split u l r) (ho:Colour u) (ha:0<a u):Arch (a u) l r:=by
  obtain ⟨hl,hr⟩:=h.criterion.mp ho.1
  refine ⟨ha,h.1,?_,?_⟩
  · have hh:=ho.2.2.1;rw [h.c_eq,mul_assoc] at hh;exact nonneg_of_mul_nonneg_right hh ha
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr h.1.le)
  rw [←h.breadth]
  have ht:=pos_of_mul_pos_right hl ha.le
  have hz:=neg_of_mul_neg_right hr ha.le
  by_cases he:r=0
  · have hj:l<0:=h.1.trans_eq he
    linarith only [mul_nonneg ht.le (sq_nonneg r),mul_neg_of_neg_of_pos hz (sq_pos_of_neg hj)]
  linarith only [mul_pos ht (sq_pos_of_ne_zero he),mul_nonpos_of_nonpos_of_nonneg hz.le (sq_nonneg l)]
lemma Arch.colour (h:Arch A l r) (hl:0<R (polynomial A l r D) l) (hr:R (polynomial A l r D) r<0):
    Colour (polynomial A l r D):=by
  have he:Split (polynomial A l r D) l r:=⟨h.2.1,rfl⟩
  have hc:0≤c (polynomial A l r D):=by change 0≤A*l*r;rw [mul_assoc];exact mul_nonneg h.1.le h.2.2.1
  exact ⟨he.criterion.mpr ⟨mul_pos h.1 hl,mul_neg_of_pos_of_neg h.1 hr⟩,h.1.le,hc,add_pos_of_pos_of_nonneg h.1 hc⟩
lemma Arch.wall (h:Arch A l r):Colour (wall A l r):=by
  let v:=Data.wall A l r
  have he:Split v l r:=⟨h.2.1,rfl⟩
  have hh:R v l+R v r=0:=by
    have hn:middle A l r*(l^2+r^2)=A*(l+r)-1:=div_mul_cancel₀ _ (width h.2.1).ne'
    change (middle A l r*l^2-2*A*l+(1- -A*(l+r))/2)+(middle A l r*r^2-2*A*r+(1- -A*(l+r))/2)=0
    linarith only [hn]
  have hg:0<(r-l)*(l+r+a v*(l-r)^2):=mul_pos (sub_pos.mpr h.2.1) h.2.2.2
  rw [←he.breadth,show R v r= -R v l by linarith only [hh]] at hg
  have hl:0<R v l:=pos_of_mul_pos_left (show 0<R v l*(l^2+r^2) by linarith only [hg]) (width h.2.1).le
  exact h.colour hl (show R v r<0 by linarith only [hl,hh])
def mix (x y s:ℝ):=(1-s)*x+s*y
lemma mix_pos (h:0<x) (k:0<y) (h':s∈Icc (0:ℝ) 1):0<mix x y s:=by
  rcases h'.1.eq_or_lt with he|he
  · simpa [mix,←he] using h
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h'.2) h.le) (mul_pos he k)
lemma Visit.foot (h:Visit f u) (ho:Colour u) (ha:0<a u) (hp:Split u l r):Visit f (wall (a u) l r):=by
  let v:=wall (a u) l r
  let L:=fun t=>polynomial (a u) l r (mix (d u) (d v) t)
  have he:L 0=u:=by simp only [L,mix,sub_zero,one_mul,zero_mul,add_zero];exact hp.2.symm
  have hh:L 1=v:=by simp only [L,mix,sub_self,zero_mul,one_mul,zero_add];rfl
  have hc:Continuous L:=by unfold L polynomial mix;fun_prop
  have hk:=hp.arch ho ha
  have hw:Split v l r:=⟨hp.1,rfl⟩
  obtain ⟨h₁,h₂⟩:=hp.criterion.mp ho.1
  obtain ⟨h₃,h₄⟩:=hw.criterion.mp hk.wall.1
  have hy (s t:ℝ): R (L s) t=mix (R u t) (R v t) s:=by
    unfold R;rw [hp.b_eq,hw.b_eq]
    change mix (d u) (d v) s*t^2-2*a u*t+(1- -a u*(l+r))/2=_
    rw [show a v=a u from rfl];unfold mix;ring
  have hf:Visit f (L 0):=he.symm ▸ h
  change Visit f v;rw [←hh]
  apply hf.move zero_le_one hc.continuousOn
  intro t ht
  apply Colour.glow
  apply hk.colour
  · change 0<R (L t) l;rw [hy]
    exact mix_pos (pos_of_mul_pos_right h₁ ha.le) (pos_of_mul_pos_right h₃ ha.le) ht
  change R (L t) r<0;rw [hy]
  have hj:=mix_pos (neg_pos.mpr (neg_of_mul_neg_right h₂ ha.le)) (neg_pos.mpr (neg_of_mul_neg_right h₄ ha.le)) ht
  unfold mix at hj ⊢;linarith only [hj]
lemma Visit.walk (h:Visit f (wall A l r))
    (ht:∀t∈Icc (0:ℝ) 1,Arch (mix A B t) (mix l k t) (mix r s t)):Visit f (wall B k s):=by
  let L:=fun t=>wall (mix A B t) (mix l k t) (mix r s t)
  have hc:ContinuousOn L (Icc 0 1):=by
    intro t hj
    have he:= (width (ht t hj).2.1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold L wall polynomial middle mix at *;fun_prop
  have hh:Visit f (L 0):=by simpa [L,mix] using h
  simpa only [L,mix,sub_self,zero_mul,one_mul,zero_add] using hh.move zero_le_one hc (fun t hj=>(ht t hj).wall.glow)
end Data
end Chambers.Portico
