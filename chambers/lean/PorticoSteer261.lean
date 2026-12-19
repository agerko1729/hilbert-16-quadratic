import PorticoGlow261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z w:Data} {s r:ℝ}
variable {l k:ℝ} {A:ℝ→Coeff}
lemma sunny (hl:Open u) (hs:0<score u) (ha:0<a u) (hz:∀p,0≤cost u z r p) (hw:Axis u z r)
    (ht:A t=model u) (hd:HasDerivAt A (delta z) t)
    (hn:∃ᶠs in 𝓝[<] t,(0:Plane)∈(field (A s)).good ∧ ¬Fall (A s)):Blank (model u):=by
  have hr:=home hl
  have hp (K:Set Plane) (hg:Guard (model u) K):Spark (model u) K:=lit hg trace hr.det (first.symm ▸ hs)
  have hq:Quiet (model u):=by
    rintro ⟨G,hG⟩
    have hg:=periodic_guard rot hr.det hG (hr.surround hG)
    have hc:=current hg hz hw (fun _ hp he=>(RegularRim.of_orbit hG _ hp he).elim)
    obtain ⟨s,⟨hm,hs⟩,he⟩:=(hn.and_eventually (along hc hg hr.simple (Zeros.finite (leading_of_good_infinity hr.inf) hr.simple) (hp _ hg) ht hd)).exists
    exact hs (he hm)
  by_contra hn
  obtain ⟨K,hg,hk⟩:=anchored hr rot hn
  obtain ⟨x,t,y,hh⟩:=hl.three ha.ne'
  have ht:Hot (model u) K:=by
    intro p hp he
    rw [trace];exact hh.warm ha hs he (hg.nonzero hp.1) ((Rotor.aligned hg hk hl hs.ne' hp.1).fair hr hg.rot he (hg.nonzero hp.1))
  exact hq.safe zero (ht.fall hr hg (hp _ hg) good fun _=>no_flat ha.ne')
def slide (u z:Data) (t:ℝ):=u+t • z
lemma cont_slide:Continuous (slide u z):=by unfold slide;fun_prop
lemma move_slide:HasDerivAt (fun s=>model (slide u z s)) (delta z) t:=by
  have he (s:ℝ):model (slide u z s)=model u+s • delta z:=by
    simpa [slide,path] using travel (u:=u) (t:= -s) (z:=z)
  simp_rw [he]
  simpa using ((hasDerivAt_id' t).smul_const (delta z)).const_add (model u)
lemma Split.roll (h:Split u l r) (hl:l<0) (hr:0<r) (ha:0<a u) (ho:Open u) (hx:0≤t)
    (hy:a u*l+3*t*r≤0):Open (slide u (one r) t):=by
  let v:=slide u (one r) t
  have hv:a v=a u+t:=by simp [v,slide,one,a]
  have hb:b v=b u-4*t*r:=by simp [v,slide,one,b];ring
  have hc:c v=c u+3*t*r^2:=by simp [v,slide,one,c];ring
  have hd:d v=d u:=by simp [v,slide,one,d]
  have he:0<a v:=hv.symm ▸ add_pos_of_pos_of_nonneg ha hx
  let k:=(a u*l+3*t*r)/a v
  have hk: a v*k=a u*l+3*t*r:=by unfold k;field_simp
  have hk':k≤0:=div_nonpos_of_nonpos_of_nonneg hy he.le
  have hg:l≤k:=by
    apply (mul_le_mul_iff_right₀ he).mp
    rw [hk,hv];linarith only [mul_nonneg hx hr.le,mul_nonpos_of_nonneg_of_nonpos hx hl.le]
  have hu:Split v k r:=by
    refine ⟨hk'.trans_lt hr,Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)⟩
    · change b v= -a v*(k+r);rw [hb,h.b_eq];linear_combination hk+r*hv
    change c v=a v*k*r;rw [hc,h.c_eq,hk];ring
  obtain ⟨h₁,h₂⟩:=h.criterion.mp ho
  have h₁':0<R u l:=pos_of_mul_pos_right h₁ ha.le
  have h₂':R v r<0:=by
    have ht:R v r=R u r:=by unfold R;rw [hd,hv,hb];ring
    exact ht.trans_lt (neg_of_mul_neg_right h₂ ha.le)
  apply hu.criterion.mpr
  refine ⟨mul_pos he ?_,mul_neg_of_pos_of_neg he h₂'⟩
  rcases hk'.eq_or_lt with hh|hh
  · unfold R;rw [hu.b_eq,hh];linarith only [mul_pos he hr]
  have hf:0<R u l*k^2:=mul_pos h₁' (sq_pos_of_neg hh)
  apply pos_of_mul_pos_left _ (sq_nonneg l)
  refine hf.trans_le ?_
  have h₁:=mul_nonneg (show 0≤1+a u*r by positivity) (show 0≤l^2-k^2 by nlinarith only [hk',hg])
  have h₂:=mul_nonneg (mul_nonneg ha.le (mul_nonneg_of_nonpos_of_nonpos hl.le hk')) (sub_nonneg.mpr hg)
  have h₃:=mul_nonneg (mul_nonneg hx (sq_nonneg l)) (show 0≤r-3*k by linarith only [hk',hr])
  unfold R;rw [h.b_eq,hu.b_eq,hd,hv];linarith only [h₁,h₂,h₃]
theorem Visit.roll (h:Visit f u) (hv:Glow u) (ha:0<a u) (hc:c u<0):
    ∃v,Visit f v ∧ Colour v ∧ 0<a v ∧ b v<0:=by
  obtain ⟨l,r,hp⟩:=hv.1.split ha.ne'
  have hm:l*r<0:=by rw [hp.c_eq,mul_assoc] at hc;exact neg_of_mul_neg_right hc ha.le
  have hl:l<0:=by by_contra! hi;exact hm.not_ge (mul_nonneg hi (hi.trans hp.1.le))
  have hr:0<r:=pos_of_mul_neg_right hm hl.le
  let L:=slide u (one r)
  let y:= -(a u*l)/(3*r)
  have hy:0<y:=div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg ha hl)) (by positivity)
  have he:a u*l+3*y*r=0:=by unfold y;field_simp;ring
  have hz:L 0=u:=by simp [L,slide]
  have hA (t:ℝ):a (L t)=a u+t:=by simp [L,slide,one,a]
  have hB (t:ℝ):b (L t)=b u-4*t*r:=by simp [L,slide,one,b];ring
  have hC (t:ℝ):c (L t)=c u+3*t*r^2:=by simp [L,slide,one,c];ring
  have hi (t:ℝ) (ht:t∈Ioc 0 y):Open (L t) ∧ 0<score (L t):=by
    have hk:=mul_le_mul_of_nonneg_right ht.2 hr.le
    refine ⟨hp.roll hl hr ha hv.1 ht.1.le (by linarith only [hk,he]),?_⟩
    have hs:=hv.2.1;unfold score at hs ⊢;rw [hA,hC]
    linarith only [hs,ht.1,mul_nonneg ht.1.le (sq_nonneg r)]
  have hj:∀t∈Icc 0 y,Glow (L t):=shine (hz.symm ▸ hv) cont_slide.continuousOn hi (by
    intro t ht hn
    apply sunny (z:=one r) (r:=0) (hi _ ht).1 (hi _ ht).2 ((hA t).symm ▸ add_pos ha ht.1)
      (fun p=>by rw [first_cost];positivity) (axis_one fun _=>first_cost) rfl move_slide hn)
  have hg:=hj y ⟨hy.le,le_rfl⟩
  have ha':0<a (L y):=(hA y).symm ▸ add_pos ha hy
  have hc':c (L y)=0:=by rw [hC,hp.c_eq];linear_combination r*he
  have h₀:Visit f (L 0):=hz.symm ▸ h
  refine ⟨L y,h₀.move hy.le cont_slide.continuousOn hj,⟨hg.1,ha'.le,hc'.ge,hg.2.1⟩,ha',?_⟩
  rw [hB,hp.b_eq];linarith only [he,mul_pos (add_pos ha hy) hr]
end Data
end Chambers.Portico
