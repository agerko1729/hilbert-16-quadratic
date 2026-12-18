import HoldMotion261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable {p:Params} {z:ℝ} {f:Coeff}
theorem Seed.time (h:Seed p) : 0<(p.base z).d ↔ 0<p.k*(2*p.i-p.v-p.b):=by
  have he:(p.base z).d=p.k*(2*p.i-p.v-p.b)/(p.i*Real.sqrt (p.k*p.v*p.b)):=by
    change 2*p.m+p.r=_
    unfold r Z m;field_simp [h.center.ne',h.length.ne'];ring
  rw [he,div_pos_iff_of_pos_right (mul_pos h.center h.length)]
theorem Core.track (h:Core p) (hi:Stop f (p.base z) p.r) (he:(p.base z).first<0):Track p:=
  ⟨h,(h.ordered hi).le,h.toSeed.time.mp hi.time,(h.toSeed.signEq.mp he).le⟩
namespace Track
variable (h:Track p)
include h
theorem signs:0<p.k ∧ p.k≤p.v ∧ p.b+p.v<2*p.i ∨ p.k<0 ∧ p.v≤p.k ∧ 2*p.i<p.b+p.v:=by
  have he:=h.order
  rcases mul_pos_iff.mp h.side with ⟨hk,hv⟩|⟨hk,hv⟩
  · rw [abs_of_pos hk,abs_of_pos hv] at he
    exact .inl ⟨hk,he,by linarith only [pos_of_mul_pos_right h.trace hk.le]⟩
  rw [abs_of_neg hk,abs_of_neg hv] at he
  exact .inr ⟨hk,by linarith only [he],by linarith only [neg_of_mul_pos_right h.trace hk.le]⟩
theorem time:0<(p.base z).d:=h.toCore.toSeed.time.mpr h.trace
theorem height:0<(p.base z).a:=by
  rw [h.toCore.toSeed.height]
  rcases mul_pos_iff.mp h.side with ⟨hk,hv⟩|⟨hk,hv⟩
  · exact div_pos (mul_pos h.plus (add_pos hk hv)) (mul_pos (mul_pos h.pos hv) h.center)
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.plus (add_neg hk hv))
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.pos hv) h.center)
theorem span:0<Rich.w (p.base z) p.r:=by
  rw [h.toCore.toSeed.width]
  exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero h.toCore.toSeed.mn) (add_pos zero_lt_one h.pos)) h.other) h.center
theorem disc:0<Rich.D (p.base z):=by
  rw [h.toCore.toSeed.disc]
  exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (npos _).ne' h.toCore.toSeed.mn) h.minus.ne') h.center.ne')
theorem ticks:0<meter (p.base z):=by
  let P:=p.base z
  have hd:0<P.d:=h.time
  have hz:P.d^2*meter P=P.a*(Glide.K P)^2-P.h*(Glide.K P)*P.d+P.b*P.d^2:=by
    unfold meter Rich.R Rich.X;field_simp
  have hk:Glide.K P=(2+p.Z)*p.m^2+3*p.s:=by unfold P base;rw [Wall.trace,r];ring
  let l:=2+p.Z
  have hj:P.d^2*meter P=(1+p.s-p.Z*p.m^2)*(l*p.m^2+3*p.s)^2-
    (l-p.Z*p.m^2)*(l*p.m^2+3*p.s)*l*p.m^2+(p.s+p.Z*p.m^2+p.m^2)*l^2*p.m^2:=by
    rw [hz,hk];unfold P base form Base.a Base.d Base.b Base.h r l;ring
  let a:=2+p.k+2*p.v-p.b
  have he:P.d^2*meter P=(p.k*a)*p.m^2*(n p.m)^2*p.W/p.i^3:=by
    rw [hj,n,h.toCore.toSeed.square,h.toCore.toSeed.size]
    unfold l Z W a
    field_simp [h.toCore.toSeed.vn,h.pos.ne',h.center.ne'];unfold i;ring
  have ha:0<p.k*a:=by
    have ht:=h.trace
    unfold a i at *
    nlinarith only [ht,h.side,sq_nonneg p.k]
  apply pos_of_mul_pos_right _ (sq_nonneg P.d)
  rw [he];exact div_pos (mul_pos (mul_pos (mul_pos ha (sq_pos_of_ne_zero h.toCore.toSeed.mn))
    (sq_pos_of_pos (npos _))) h.wind) (pow_pos h.center _)
theorem stop (he:Edge f (p.point z)):Stop f (p.base z) p.r:=by
  have ht:Shut (p.base z) p.r:=he.close h.time
  refine ⟨ht,he,h.height,h.span,h.disc,h.ticks,ht.pressure_pos h.ticks,?_⟩
  exact fun hb=>hb.surplus.ne' (Wall.surplus _ _ _ _)
end Track
end Chambers.Sct.Hold.Wall.Params