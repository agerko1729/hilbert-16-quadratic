import RichReach261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich.meets
variable {P:Base} {r:ℝ} (h:meets P r) (hd:0<P.d) (he:P.first<0)
include h hd he
theorem width : 0<w P r := by
  refine lt_of_le_of_ne h.span ?_
  intro eq
  have ha : 0<L P r := by linarith only [h.regular hd he,eq]
  have ht : P.d*(r-X P)=L P r := by
    have e:=X_eq P hd.ne'
    unfold Glide.K at e
    unfold w at eq
    unfold L
    linear_combination -e+2*eq
  have hu : P.d<r := by
    have hp:=h.open_pressure hd he
    rw [pressure,←eq] at hp
    have hv:=mul_nonneg hd.le h.space
    unfold cap at hv
    apply lt_of_mul_lt_mul_right _ ha.le
    linarith only [hp,hv]
  let G (s:ℝ):=(s-m P r)^2+surplus P r
  have hw : G r=L P r := by unfold G; rw [derivative,←eq,add_zero]
  have hj : G r<3*(r-X P)*(r+r-P.d) := by
    rw [hw]
    have hv:=mul_pos (pos_of_mul_pos_right (ht.symm ▸ ha) hd.le) (sub_pos.mpr hu)
    linarith only [ha,ht,hv]
  have hh : ∀ᶠ z:Plane in 𝓝 (0,r), G z.2<3*(z.2-X P)*(z.2+r-P.d) := by
    apply ContinuousAt.eventually_lt _ _ hj <;> (try unfold G) <;>fun_prop
  obtain ⟨z,⟨hz,hb⟩,hc⟩:=(h.and_eventually hh).exists
  have hv:=hb.root
  rw [past,cubic,split P r z.2 h.root] at hv
  have hx : w (past P z) z.2=z.1+(z.2-r)*(z.2+r-P.d) := by
    obtain ⟨_,eb,_,ed⟩:=coordinates P (-z.1)
    simp only [w,past,eb,ed]
    unfold w at eq
    linear_combination -eq
  have hp:=mul_pos hb.width (show 0<G z.2 from add_pos_of_nonneg_of_pos (sq_nonneg _) (h.unpinch hd he))
  rw [hx] at hp
  change (z.2-r)*G z.2-3*(-z.1)*(z.2-X P)=0 at hv
  linarith only [hp,mul_lt_mul_of_pos_left hc hz,congrArg (fun v:ℝ=>v*(z.2+r-P.d)) hv]
theorem two (ha:0<P.a) : 0<D P := by
  have hv : 0≤D P := h.persist (F:=fun P _=>D P) (by unfold D Base.a Base.b Base.h past advance;fun_prop) fun _ _ g=>g.disc.le
  refine lt_of_le_of_ne hv ?_
  intro eq
  let j:=P.h/(2*P.a)
  have eh:P.h=2*P.a*j := by unfold j;field_simp
  have eb:P.b=P.a*j^2 := by
    unfold D at eq
    unfold j;field_simp;linear_combination eq
  have ef:P.first=P.d*P.a*(1+3*j^2-2*X P*j) := by
    have ex:=X_eq P hd.ne'
    rw [Glide.ell,←ex]
    unfold Glide.K at ex
    unfold Glide.c
    rw [eh,eb];rw [eb] at ex
    linear_combination P.d*ex
  have hi:2*j^2-3*X P*j-1<0 := by
    rw [ef] at he
    have he':=neg_of_mul_neg_right he (mul_pos hd ha).le
    linarith only [he',sq_nonneg j]
  let f (z:Plane):=4*P.a*(2*j^2-3*X P*j-1)+z.1*(9*(X P)^2+8)
  have hg:∀ᶠ z:Plane in 𝓝 (0,r),f z<0 := by
    apply (show Continuous f by unfold f;fun_prop).continuousAt.eventually_lt continuousAt_const
    simpa [f] using mul_neg_of_pos_of_neg (show 0<4*P.a by positivity) hi
  obtain ⟨z,⟨hz,hw⟩,hk⟩:=(h.and_eventually hg).exists
  have hx : D (past P z)=z.1*f z := by
    obtain ⟨ea,ea',ec,_⟩:=coordinates P (-z.1)
    simp only [past,D,ea,ea',ec,eh,eb,f]
    ring
  exact (hx ▸ hw.disc).not_ge (mul_neg_of_pos_of_neg hz hk).le
end Chambers.Sct.Rich.meets