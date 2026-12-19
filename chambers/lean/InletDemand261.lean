import InletSurvey261

/-! Uniform distance of a split supported positive
    first coefficient from coalescence at the mark. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Node.Elliptic (Trap)
open FourCycles (Params)
variable (a:Sheet)
def data:Params:=⟨a.q,a.C/a.B^2,a.B/a.P,(-1-a.Δ+a.B-2*a.C)/(a.B*a.P),(2+a.q+a.Δ-a.B+a.C)/a.P^2⟩
theorem rootdata (h:0<a.P) (hb:0<a.B):∃ w:(project (a.F 0)).Roots,w.params=a.data:=by
  rw [a.pr]
  let w:(a.chart 0).Roots:=⟨1,a.P/a.B,one_pos,div_pos h hb,by simpa [chart] using hb.ne',
    by dsimp [chart];field_simp;ring,by dsimp [chart];field_simp;unfold P;ring⟩
  refine ⟨w,?_⟩
  simp [w,FourCycles.Perko.Chart.Roots.params,chart,data]
  field_simp;trivial
theorem beta (h:0<a.P) (hb:0<a.B):
    a.B*a.P*(a.data.β-(1+a.data.A)*a.data.C)=1+a.Δ-a.B-(a.data.A-1)*(1+a.q)*a.data.A:=by
  have he:0<a.P+a.B:=add_pos h hb
  have hi:1+2*a.q=a.P:=rfl
  unfold Params.β Params.R Params.xNull
  simp [data,hi]
  field_simp
  unfold P;ring
def Rich:=a.q<1/3 ∧ 4-2*a.q≤a.B ∧ 1≤a.Δ

variable {a}
namespace Valid
variable (h:a.Valid)
include h
theorem demand (hs:0<a.sign) (hp:Trap (a.F 0)):a.Rich:=by
  obtain ⟨he,hb,hq⟩:=h.depth hs hp
  obtain ⟨w,hw⟩:=a.rootdata h.leading hb
  have hl:¬weakBound a.data:=by
    rw [←hw]
    exact mt ((h.range 0).shallow_of (by rw [a.pr];simpa [chart]) w) he
  unfold weakBound at hl
  push Not at hl
  have hA:0<a.data.A:=div_pos hb h.leading
  have ha:4-2*a.q≤a.B:=by
    have hv:=hl.1
    unfold Params.pStar Params.k Params.p at hv
    rw [le_div_iff₀ (add_pos one_pos hA)] at hv
    change 2*(1+(1-a.q))/5*(1+a.data.A)≤a.data.A at hv
    have hx:a.data.A*(1+2*a.q)=a.B:=div_mul_cancel₀ _ h.leading.ne'
    linarith only [hv,hx]
  refine ⟨hq,ha,?_⟩
  have hAA:1<a.data.A:=(one_lt_div h.leading).mpr (by unfold P;linarith only [ha,hq])
  have ht:a.data.C≤a.data.θ:=by
    have hk:=sub_pos.mpr h.1.2
    have hr:=h.1.1
    change _≤a.data.C+a.q*(1+a.q)/((1-a.q)*(1+2*a.q)^2)
    exact le_add_of_nonneg_right (by positivity)
  have hc:0<a.data.C:=div_pos h.2.2.2.1 (sq_pos_of_pos hb)
  have hd:0≤a.data.β-(1+a.data.A)*a.data.C:=by
    have hk:0≤125*a.data.k-32:=by change 0≤125*(1-a.q)-32;linarith only [hq]
    linarith only [hl.2.2.2,mul_nonneg hk (mul_pos (add_pos one_pos hA) (hc.trans_le ht)).le,
      mul_le_mul_of_nonneg_left ht (add_pos one_pos hA).le]
  have hh:=mul_nonneg (mul_pos hb h.leading).le hd
  rw [a.beta h.leading hb] at hh
  linarith only [hh,ha,hq,mul_pos (mul_pos (sub_pos.mpr hAA) (add_pos one_pos h.1.1)) hA]
theorem needs_split (hs:0<a.sign) (hp:Trap (a.F 0)):a.Split:=by
  have hd:=h.demand hs hp
  have hh:a.u<0:=by
    by_contra! hu
    have hi:=hd.2.1
    unfold B at hi
    linarith only [hi,hd.1,mul_nonneg h.1.1.le (show 0≤1+a.u+a.v+a.w by linarith only [hu,h.2.1,h.2.2.1])]
  rcases h.order with h₁|h₁|h₁
  · exact h₁
  · exact (hh.not_gt h₁.1).elim
  exact (hh.not_gt h₁.1).elim
theorem outer_rises (ho:a.Outer):0<a.sign:=by
  have hv (x:ℝ) (hx:0<x) (hy:x<1):1<1/(1-x):=(lt_div_iff₀ (sub_pos.mpr hy)).mpr (by linarith only [hx])
  have hk:2<a.V:=by
    unfold V
    linarith only [hv _ ho.1 (h.sorted.2.2.trans ho.2),hv _ (ho.1.trans h.sorted.1) (h.sorted.2.1.trans ho.2),
      hv _ (ho.1.trans h.sorted.2.2) ho.2]
  have hh:2≤a.Z:=by
    have he:0<3-a.u-a.v-a.w:=by linarith only [ho.2,h.sorted.1,h.sorted.2.1]
    unfold Z B P;linarith only [mul_pos h.1.1 he]
  unfold sign P
  linarith only [hk,mul_le_mul_of_nonneg_right hh (show 0≤a.V+a.q by linarith only [hk,h.1.1])]
theorem no_outer (ho:a.Outer):¬Trap (a.F 0):=fun he=>(h.needs_split (h.outer_rises ho) he).1.not_gt (ho.1.trans h.sorted.1)
end Valid
theorem Carries.split_or_inner (h:a.Carries f):a.Split ∨ (a.Inner ∧ a.sign≤0):=by
  have k:=h.choose
  rcases k.order with ho|ho|ho
  · exact .inl ho
  · exact (k.no_outer ho h.trap).elim
  exact .inr ⟨ho,le_of_not_gt fun he=>(k.needs_split he h.trap).1.not_gt (one_pos.trans ho.2.2)⟩
end Sheet

end Chambers.Sct.Inlet
