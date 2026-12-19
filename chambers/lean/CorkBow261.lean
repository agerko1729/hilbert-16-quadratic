import CorkSouth261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
namespace Bow
def A (a:Sheet):=a.B/a.P
def L (a:Sheet):=125*(1-a.q)/32
def Q (a:Sheet):=(1+a.q)/(1-a.q)
def D (a:Sheet):=a.w*a.u*a.v+Q a*(A a)^2
def M (a:Sheet):=(A a+a.u)*(A a+a.v)
def R (a:Sheet):=(A a+a.w)/(1+A a)
def safe (a:Sheet):=1/3<a.q ∨ a.B<4-2*a.q ∨ R a*M a<L a*D a
def aboard (a:Sheet):=a.Side ∧ A a+a.v<0 ∧ 0<a.sign ∧ safe a
def reached (f:Coeff):=∃a:Sheet,aboard a ∧ a.bears f
variable (h:a.Side)
include h
theorem pos:0<A a:=div_pos h.bp h.good.leading
theorem equal:A a*a.P=a.B:=div_mul_cancel₀ _ h.good.leading.ne'
theorem rate:0<R a ∧ R a<1:=⟨div_pos (add_pos (pos h) h.split.2.1) (add_pos one_pos (pos h)),(div_lt_one (add_pos one_pos (pos h))).mpr (by linarith only [h.split.2.2])⟩
theorem high:0<Q a:=div_pos (add_pos one_pos h.good.1.1) (sub_pos.mpr h.good.1.2)
theorem θ:a.data.θ*a.B^2=a.q*D a:=by
  have hp:=h.good.leading;have hb:=h.bp;have hk:=sub_pos.mpr h.good.1.2
  change (a.C/a.B^2+a.q*(1+a.q)/((1-a.q)*a.P^2))*a.B^2=_
  unfold D Q A C;field_simp
theorem β:a.data.β*a.B^2=a.q*M a*(A a+a.w):=by
  have hm:=h.margin
  obtain ⟨w,hw⟩:=a.rootdata h.good.leading h.bp
  rw [Laguna.beta,back_data (by rw [a.pr];simpa [chart] using h.bp) w,hw] at hm
  have he (x:ℝ):a.B+a.P*x=a.P*(A a+x):=by linarith only [equal h]
  rw [he a.u,he a.v,he a.w] at hm
  apply mul_right_cancel₀ (pow_ne_zero 3 h.good.leading.ne')
  unfold M;linear_combination hm
theorem ratio:R a*M a<L a*D a ↔ a.data.β<(1+a.data.A)*125*a.data.k*a.data.θ/32:=by
  have hg:0<1+A a:=add_pos one_pos (pos h)
  change R a*M a<L a*D a ↔ a.data.β<(1+A a)*125*(1-a.q)*a.data.θ/32
  have he:a.q*(1+A a)*(R a*M a-L a*D a)=a.B^2*(a.data.β-(1+A a)*125*(1-a.q)*a.data.θ/32):=by
    have hr:(1+A a)*R a=A a+a.w:=mul_div_cancel₀ _ hg.ne'
    unfold L
    linear_combination a.q*M a*hr - β h + (1+A a)*125*(1-a.q)/32*θ h
  have helper {u v:ℝ} (hu:0<u):u*v<0 ↔ v<0:=by simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left hu : u*v<u*0 ↔ _)
  rw [←sub_neg,←sub_neg (a:=a.data.β),←helper (mul_pos h.good.1.1 hg),he,helper (sq_pos_of_pos h.bp)]
theorem shallow (hs:safe a):OpenShallow (a.F 0):=by
  obtain ⟨w,hw⟩:=a.rootdata h.good.leading h.bp
  apply (h.good.range 0).shallow_of (by rw [a.pr];simpa [chart] using h.bp) w
  rw [hw]
  rcases hs with hq|ha|hh
  · exact .inr (.inl hq)
  · left
    change A a/(1+A a)<2*(1+(1-a.q))/5
    have hv:=equal h
    unfold P at hv
    rw [div_lt_iff₀ (add_pos one_pos (pos h))]
    linarith only [hv,ha]
  exact .inr (.inr (.inr ((ratio h).mp hh)))
theorem side_sign (hs:A a+a.v<0):0<M a ∧ M a<a.u*a.v:=by
  have hu:A a+a.u<0:=by linarith only [hs,h.good.sorted.1]
  exact ⟨mul_pos_of_neg_of_neg hu hs,by unfold M;linarith only [mul_neg_of_pos_of_neg (pos h) (add_neg hu h.split.1)]⟩
theorem both (hs:A a+a.v<0):0<Laguna.beta (a.F 0):=by
  obtain ⟨w,hw⟩:=a.rootdata h.good.leading h.bp
  rw [Laguna.beta,back_data (by rw [a.pr];simpa [chart] using h.bp) w,hw]
  apply pos_of_mul_pos_left _ (sq_nonneg a.B)
  rw [β h];exact mul_pos (mul_pos h.good.1.1 (side_sign h hs).1) (add_pos (pos h) h.split.2.1)
omit h in
theorem aboard.warm (h:aboard a):a.WarmSplit:=⟨h.1,h.2.2.1,shallow h.1 h.2.2.2,.inr ⟨by simpa using h.1.bp,both h.1 h.2.1⟩⟩
end Bow
end Sheet
end Chambers.Sct.Inlet
