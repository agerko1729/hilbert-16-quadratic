import RichPoles261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
def past (P:Base) (z:Plane) := advance P (-z.1)
def meets (P:Base) (r:ℝ) := ∃ᶠ z:Plane in 𝓝 (0,r),0<z.1 ∧ Box (past P z) z.2
theorem now (P:Base) (r:ℝ) : past P (0,r)=P := by simp [past,advance]
variable {P:Base} {r:ℝ}
namespace meets
variable (h:meets P r)
include h
theorem persist {F:Base→ℝ→ℝ}
    (hc : ContinuousAt (fun z:Plane => F (past P z) z.2) (0,r))
    (he : ∀P s,Box P s → 0≤F P s) : 0≤F P r := by
  by_contra! hv
  have ht : ∀ᶠ z:Plane in 𝓝 (0,r),F (past P z) z.2<0 := hc.eventually_lt continuousAt_const (by simpa [now] using hv)
  obtain ⟨z,⟨_,hz⟩,hx⟩:=(h.and_eventually ht).exists
  exact hx.not_ge (he _ _ hz)
theorem root : P.cubic r=0 := by
  have hc : Continuous (fun z:Plane => (past P z).cubic z.2) := by
    unfold Base.cubic Base.a Base.b Base.h Base.d past advance;fun_prop
  by_contra hn
  obtain ⟨z,⟨_,hz⟩,hx⟩:=(h.and_eventually (hc.continuousAt.eventually_ne (by simpa only [now] using hn))).exists
  exact hx hz.root
theorem narrow : 0≤surplus P r := h.persist (by unfold surplus u m w Base.a Base.b Base.d past advance;fun_prop) fun _ _ g=>g.surplus.le
theorem span : 0≤w P r := h.persist (by unfold w Base.b Base.d past advance;fun_prop) fun _ _ g=>g.width.le
theorem bound : 0≤L P r := h.persist (by unfold L Base.a Base.d past advance;fun_prop) fun _ _ g=>g.axis.le
theorem space : 0≤cap P r := h.persist (by unfold cap L Base.a Base.d past advance;fun_prop) fun _ _ g=>g.active.le
theorem open_pressure (hd:0<P.d) (he:P.first<0) : 0<pressure P r := by
  refine lt_of_le_of_ne (h.persist (by unfold pressure L w Base.a Base.b Base.d past advance;fun_prop) fun _ _ g=>g.amplitude.le) ?_
  intro eq
  rw [jump P r h.root eq.symm] at he
  exact he.not_ge (mul_nonneg hd.le h.space)
theorem regular (hd:0<P.d) (he:P.first<0) : 0<L P r+w P r := by
  have hh:=h.open_pressure hd he
  rcases h.span.eq_or_lt with e|v
  · rcases h.bound.eq_or_lt with y|q
    · rw [pressure,←e,←y] at hh
      nlinarith only [hh,mul_pos hd (show 0<1+r^2 by positivity)]
    linarith
  exact add_pos_of_nonneg_of_pos h.bound v
theorem unpinch (hd:0<P.d) (he:P.first<0) : 0<surplus P r := by
  refine lt_of_le_of_ne h.narrow ?_
  intro eq
  let q:=m P r
  have hp:=h.open_pressure hd he
  have hk:=h.regular hd he
  have hv : 0<(q-r)^2 := by rw [←derivative,←eq] at hk;nlinarith only [hk]
  have he₀ : P.cubic q=0 := by simp [split P r q h.root,q,←eq]
  have hs : P.d*(q-X P)=3*(1-P.a-q*r) := by
    have hx:=X_eq P hd.ne'
    unfold Glide.K at hx
    unfold surplus u w m at eq
    unfold q m
    linear_combination -hx+2*eq
  have hw : (1-P.a-q*r)*(L P r+w P r)=(q-r)*(q*L P r+r*w P r) := by
    unfold surplus u w m at eq
    unfold q L w m
    linear_combination -(1-P.a+2*r^2-P.d*r)*eq
  have hu : 2*(q*L P r+r*w P r)= -(pressure P r+P.d*cap P r) := by unfold q m pressure cap;ring
  have hj : 0>q*L P r+r*w P r := by linarith only [hp,mul_nonneg hd.le h.space,hu]
  have hf : (q-r)*(q-X P)<0 := by
    apply neg_of_mul_neg_left _ (mul_pos hd hk).le
    calc
      (q-r)*(q-X P)*(P.d*(L P r+w P r))=3*(q-r)^2*(q*L P r+r*w P r) := by
        linear_combination (q-r)*(L P r+w P r)*hs+3*(q-r)*hw
      _<0:=mul_neg_of_pos_of_neg (mul_pos (by norm_num) hv) hj
  have e : ∀ᶠ z:Plane in 𝓝 (0,r), (q-z.2)*(q-X P)<0 :=
    (show Continuous (fun z:Plane=>(q-z.2)*(q-X P)) by fun_prop).continuousAt.eventually_lt continuousAt_const hf
  obtain ⟨z,⟨ht,hz⟩,hneg⟩:=(h.and_eventually e).exists
  have hh:=split _ _ q hz.root
  rw [show (past P z).cubic q=3*z.1*(q-X P) by rw [past,cubic,he₀];ring] at hh
  have hh' := congrArg (fun x:ℝ=>x*(q-z.2)) hh
  have ha:=mul_neg_of_pos_of_neg ht hneg
  have hb:=mul_nonneg (sq_nonneg (q-z.2)) (add_nonneg (sq_nonneg (q-m (past P z) z.2)) hz.surplus.le)
  linarith only [hh',ha,hb]
end meets
end Chambers.Sct.Rich