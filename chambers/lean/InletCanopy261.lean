import InletRide261

/-! The complementary secant of the far pair also bounds
    marked periodic orbits, uniformly up to the nodal trace. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def rot:Sheet:=((a.q,a.v),(a.w,a.u))
theorem rotF (t:ℝ):a.rot.F t=a.F t:=by simp [rot,F,B,C,Δ,q,u,v,w];constructor <;> ring_nf;simp
def roof (p:Plane):= -a.rot.wall p
theorem gapW (h:a.Valid) (k:a.Inner) (hp:p∈a.strip):gap a.w p<0:=by
  have hg:0<1+p.2:=(one_div_pos.mpr (one_pos.trans k.2.2)).trans hp.1
  have hu:gap a.w p<gap a.v p:=sub_lt_sub_left (mul_lt_mul_of_pos_right h.sorted.2.1 hg) 1
  exact hu.trans (k.gaps hp).2
variable {a}
theorem Inner.canopy (k:a.Inner) (h:a.Valid) (hw:t^2≤4*a.Δ):a.rot.σ t<0:=by
  have hv:=sub_pos.mpr k.2.2
  have hu:=sub_pos.mpr (k.2.2.trans h.sorted.2.1)
  have hy:=mul_pos hv hu
  have he:a.q*(1-a.u)<1:=by linarith only [mul_pos h.1.1 k.1,h.1.2]
  have hg:a.Δ<(a.v-1)*(a.w-1):=by unfold Δ;linarith only [mul_lt_mul_of_pos_right he hy]
  have hs:t<a.v+a.w-2:=by nlinarith only [hw,hg,hv,hu,sq_nonneg (a.v-a.w)]
  have hp:a.rot.σ t=t-(a.v+a.w-2)-(1-a.q)*((a.v-1)*(a.w-1)):=by simp [rot,σ,B,q,u,v,w];ring
  rw [hp];exact sub_neg.mpr ((sub_neg.mpr hs).trans (mul_pos (sub_pos.mpr h.1.2) hy))
theorem Inner.roof (k:a.Inner) (h:a.Valid) (hs:t^2≤4*a.Δ) (hg:(field (a.F t)).PeriodicOrbit K)
    (hh:FourCycles.Surrounds K 0):∀p∈K,0<a.roof p:=by
  have hstrip:=k.strip hg hh
  have hn:=k.canopy h hs
  obtain ⟨z,hz,hu,⟨T,hT,hper⟩,rfl⟩:=hg
  let V:=a.roof ∘ z
  have hv (s:ℝ):HasDerivAt V (-a.rot.side t (z s)) s:=
    (a.rot.rate_wall (by rw [a.rotF,←field_eval];exact hz s)).neg
  have hc:Continuous V:=continuous_iff_continuousAt.mpr fun s=>(hv s).continuousAt
  have hd (s:ℝ) (he:V s=0):0<deriv V s:=by
    have hp:=hstrip (mem_range_self s)
    have hf:a.rot.wall (z s)=0:=neg_eq_zero.mp he
    rw [(hv s).deriv,side,a.rot.wet,hf,mul_zero,mul_zero,zero_add,zero_add]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hn (mul_pos_of_neg_of_neg (k.gaps hp).2 (a.gapW h k hp)))
  have hN (s:ℝ):V s≠0:=by
    intro he
    have ht:=Ribbon.rise hc hd (lt_add_of_pos_right s hT) he.ge
    have hh:V (s+T)=V s:=congrArg a.roof (hper s)
    exact (hh.trans he).not_gt ht
  obtain ⟨_,⟨u,rfl⟩,hu⟩:=Collar.meet hh (v:=(a.v*a.w,1)) (by simp)
  have ht:0<V u:=by
    simp [wedge] at hu
    change 0< -((z u).1+(1-a.v)*(a.w-1)-a.v*a.w*(z u).2)
    linarith only [hu,mul_neg_of_neg_of_pos (sub_neg.mpr k.2.2) (sub_pos.mpr (k.2.2.trans h.sorted.2.1))]
  rintro _ ⟨s,rfl⟩;by_contra! he
  obtain ⟨u,hu⟩:=intermediate_value_univ s u hc ⟨he,ht.le⟩
  exact hN u hu
end Sheet
end Chambers.Sct.Inlet
