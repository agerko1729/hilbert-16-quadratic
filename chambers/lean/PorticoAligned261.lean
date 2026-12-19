import PorticoUncut261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Rotor
open Data (model)
variable {u:Data} {s:ℝ}
variable (hn:v≠0) (hd:D u v=0)
    (hg:Guard (model u) K) (hk:Carrier (model u) K)
include hn hd hg in
theorem outside {z:ℝ→Plane} {w:ℝ→ℝ} (hz:History (model u) K z w) (ht:x<y):∃r∈Ioo x y,yy v (z r)≠0:=by
  by_contra! hh
  obtain ⟨r,hr,hv⟩:=exists_between ht
  have he:yy v ∘ z=ᶠ[𝓝 r] fun _=>0:=(show ∀ᶠs in 𝓝 r,s∈Ioo x y from Ioo_mem_nhds hr hv).mono fun _ h=>hh _ h
  have hy:yy v (z r)=0:=he.self_of_nhds
  have hp:xx v (z r)≠0:=fun hx=>hg.nonzero (hz.path _) (not_both hn hx hy)
  have hi:=(ver_D (v:=v) (hz.ode r)).unique ((hasDerivAt_const r _).congr_of_eventuallyEq he)
  rw [vertical hn,hd,hy] at hi;simp only [zero_mul,mul_zero,add_zero,zero_pow (by decide:2≠0)] at hi
  exact mul_ne_zero (hz.pos _).ne' hp hi
include hn hd hg hk in
lemma plane (he:E u v≠0) (hh:H u v≠0) (hp:p∈K):0<Hinge.spin (model u) p v:=by
  let e:=E u v
  let a:=H u v
  let c:=e*a
  have hc:c≠0:=mul_ne_zero he hh
  let L:=fun p=>c*(1+e*yy v p)
  have hL:Continuous L:=continuous_const.mul (continuous_const.add (continuous_const.mul cyy))
  have ht:=same hk hL (by
    intro z w hz
    let A:=fun t=>w t*e*xx v (z t)
    let B:=fun t=>w t*c^2*yy v (z t)^2
    have ha:Continuous A:=(hz.speed.mul continuous_const).mul (cxx.comp hz.cont)
    have hD (t:ℝ):HasDerivAt (L ∘ z) (A t*L (z t)+B t) t:=by
      apply ((((ver_D (v:=v) (hz.ode t)).const_mul e).const_add 1).const_mul c).congr_deriv
      rw [vertical hn,hd];unfold L A B c e a;ring
    have hb (t:ℝ):0<w t*c^2:=mul_pos (hz.pos t) (sq_pos_of_ne_zero hc)
    refine ⟨Barrier.scale A,Barrier.scale_pos _,arrow ha hD (fun t=>mul_nonneg (hb t).le (sq_nonneg _)) ?_⟩
    intro x y hxy
    obtain ⟨r,hr,hh⟩:=outside hn hd hg hz hxy
    exact ⟨r,hr,mul_pos (hb r) (sq_pos_of_ne_zero hh)⟩)
  obtain ⟨w,hw,_,hy⟩:=rayX hn hg he
  have hi:L w=c:=by simp [L,hy]
  rw [spin hn hd]
  apply mul_pos (sq_pos hn)
  rcases ht with hh|hh
  · exact pos_of_mul_pos_right (hh _ hp) (hi ▸ hh _ hw).le
  exact pos_of_mul_neg_right (hh _ hp) (hi ▸ hh _ hw).le
include hg hk in
theorem aligned (hl:leadingTag (model u)= -2) (hs:Data.score u≠0) (hp:p∈K):Hinge.Aligned (model u) p:=by
  intro v hn hd
  exact plane hn hd hg hk (right_ne_zero_of_mul (side hn hd hl).ne) (uncut hn hd hl hg hk hs) hp
include hg hk in
theorem unique (hl:leadingTag (model u)= -2) (hs:Data.score u≠0) (hp:p∈K) (hq:q∈K)
    (ha:vel (model u) p=0) (hb:vel (model u) q=0):p=q:=by
  have hr:Corners.Room (model u) 0:=⟨hl,Data.zero,Data.det0.symm ▸ zero_lt_one⟩
  have ha₁:= (aligned hg hk hl hs hp).fair hr hg.rot ha (hg.nonzero hp)
  have hb₁:= (aligned hg hk hl hs hq).fair hr hg.rot hb (hg.nonzero hq)
  by_contra hn
  have he:=Hinge.flip ha hb
  linarith only [he,ha₁ q hb (Ne.symm hn) (hg.nonzero hq),hb₁ p ha hn (hg.nonzero hp)]
end Rotor
end Chambers.Portico
