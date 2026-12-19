import InletSide261

/-! A positive affine function on the marked strip is strictly
    monotone close to the passive saddle. Its minimum on any
    marked periodic orbit therefore stays uniformly positive. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet) {i α:ℝ}
def gauge (i α:ℝ) (p:Plane):=a.wall p+α*gap i p
def eps (i α t:ℝ):=a.σ t-α*i
def Rg (i α t:ℝ) (p:Plane):=a.drift p+(1+p.2)*a.eps i α t
theorem dGauge {z:ℝ→Plane} (hz:HasDerivAt z (vel (a.F t) (z s)) s):
    HasDerivAt (a.gauge i α ∘ z) (a.Rg i α t (z s)*a.wall (z s)+a.eps i α t*(gap a.u (z s)*gap a.v (z s))) s:=by
  have dy:HasDerivAt (fun u=>(z u).2) _ _:=hz.snd
  have hh:HasDerivAt (fun u=>gap i (z u)) _ _:=((dy.const_add 1).const_mul i).const_sub 1
  refine ((a.rate_wall hz).add (hh.const_mul α)).congr_deriv ?_
  unfold Rg side eps;rw [a.wet];ring
def restore (i α:ℝ) (v:Plane):Plane:=
  let y:=(1-v.2/α)/i-1
  (v.1-(1-a.u)*(a.v-1)+a.u*a.v*y,y)
theorem entry (hi:i≠0) (ha:α≠0) (p:Plane):a.restore i α (a.wall p,α*gap i p)=p:=by
  unfold restore wall gap
  ext<;>dsimp <;>field_simp <;>ring
theorem start_restore (h:i=a.u ∨ i=a.v) (hi:i≠0) (ha:α≠0):a.restore i α 0=point i:=by
  rw [←a.entry hi ha (point i)]
  have hg:gap i (point i)=0:=by simp [gap,point,hi]
  rw [hg,a.chord h hi,mul_zero];rfl
variable {a}
def Passive (a:Sheet) (t i:ℝ):=(i=a.u ∧ 0<a.σ t) ∨ (i=a.v ∧ a.σ t<0)
namespace Passive
variable (h:a.Passive t i) (hh:a.Inner) (hv:a.Valid)
include h
theorem ne:a.σ t≠0:=by rcases h with h|h;exact h.2.ne';exact h.2.ne
theorem either:i=a.u ∨ i=a.v:=h.imp And.left And.left
include hh
theorem index : 0 < i :=by rcases h.either with rfl|rfl;exact hh.1;exact one_pos.trans hh.2.2
theorem inside (hp:p∈a.strip):0<a.σ t*gap i p:=by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact mul_pos h (hh.gaps hp).1
  exact mul_pos_of_neg_of_neg h (hh.gaps hp).2
include hv
theorem drifts:a.σ t*a.drift (point i)<0:=by
  have hp:=h.index hh
  have hk:i<a.w:=by
    rcases h.either with rfl|rfl;exact hv.2.1.trans hv.2.2.1;exact hv.2.2.1
  have h₁:a.σ t*(1-i)>0:=by
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact mul_pos h (sub_pos.mpr hh.2.1)
    exact mul_pos_of_neg_of_neg h (sub_neg.mpr hh.2.2)
  have he:a.σ t*a.drift (point i)=a.σ t*(1-i)*a.q*(i-a.w)/i:=by
    unfold drift point;dsimp;field_simp
  rw [he];exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos h₁ hv.1.1) (sub_neg.mpr hk)) hp
theorem tune:∃α,0<α*a.σ t ∧ 0<a.σ t*a.eps i α t ∧ a.σ t*a.Rg i α t (point i)<0:=by
  have hp:=h.index hh
  let A:=fun u:ℝ=>(1-u)*a.σ t/i
  have hc:Continuous (fun u=>a.σ t*a.Rg i (A u) t (point i)):=by unfold Rg eps A;fun_prop
  have e (u):a.eps i (A u) t=u*a.σ t:=by unfold eps A;field_simp;ring
  have hn:a.σ t*a.Rg i (A 0) t (point i)<0:=by simpa [Rg,e] using h.drifts hh hv
  obtain ⟨u,hu,hk⟩:=((show ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).and
    ((hc.continuousAt.eventually_lt_const hn).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨A u,?_,?_,hk⟩
  · unfold A;rw [div_mul_eq_mul_div,mul_assoc];exact div_pos (mul_pos (sub_pos.mpr hu.2) (mul_self_pos.mpr h.ne)) hp
  rw [e,mul_left_comm];exact mul_pos hu.1 (mul_self_pos.mpr h.ne)
theorem clip:∃α δ:ℝ,0<δ ∧ ∀ᶠ s in 𝓝 t,∀K,(field (a.F s)).PeriodicOrbit K →
    FourCycles.Surrounds K 0 → ∀p∈K,δ≤a.gauge i α p:=by
  obtain ⟨α,ha,he,hg⟩:=h.tune hh hv
  have hn:=left_ne_zero_of_mul ha.ne'
  have hi:=(h.index hh).ne'
  have cR:Continuous (fun z:ℝ×Plane=>a.σ t*a.Rg i α z.1 (a.restore i α z.2)):=by
    unfold Rg eps σ drift restore; fun_prop
  have cr:∀ᶠ z:ℝ×Plane in 𝓝 (t,0),a.σ t*a.Rg i α z.1 (a.restore i α z.2)<0:=
    cR.continuousAt.eventually_lt_const (by dsimp;rw [a.start_restore h.either hi hn];exact hg)
  obtain ⟨X,hX,Y,hY,hsub⟩:=mem_nhds_prod_iff.mp cr
  obtain ⟨δ,hδ,hδ'⟩:=Metric.mem_nhds_iff.mp hY
  have cE:Continuous (fun s=>a.σ t*a.eps i α s):=by unfold eps σ;fun_prop
  have cS:Continuous a.σ:=by unfold σ;fun_prop
  refine ⟨α,δ,hδ,?_⟩
  filter_upwards [hX,cE.continuousAt.eventually_const_lt he,cS.continuousAt.eventually_ne h.ne] with s hs he hn' K hK hk
  have hstrip:=hh.strip hK hk
  have hw:=hh.wall hn' hK hk
  obtain ⟨z,hz,hu,⟨T,hT,hper⟩,rfl⟩:=hK
  let L:FourCycles.Loop (field (a.F s)):=⟨z,hz,hu,T,hT,hper⟩
  have cg:Continuous (a.gauge i α):=by unfold gauge wall gap;fun_prop
  obtain ⟨r,hr⟩:=L.compact.exists_isMinOn (range_nonempty L.z) cg.continuousOn
  obtain ⟨⟨u,rfl⟩,hr⟩:=hr
  have hm:IsLocalMin (a.gauge i α ∘ z) u:=Eventually.of_forall fun v=>hr (mem_range_self v)
  have hd:=hm.hasDerivAt_eq_zero (a.dGauge (by rw [←field_eval];exact hz u))
  have h₁:=hw _ (mem_range_self u)
  have hp:=hstrip (mem_range_self u)
  have h₂:0<α*gap i (z u):=by
    have h₃:=mul_pos ha (h.inside hh hp)
    rw [show α*a.σ t*(a.σ t*gap i (z u))=(α*gap i (z u))*(a.σ t)^2 by ring] at h₃
    exact pos_of_mul_pos_left h₃ (sq_nonneg _)
  have hc:δ≤a.gauge i α (z u):=by
    by_contra! hc
    let v:Plane:=(a.wall (z u),α*gap i (z u))
    have hv:v∈Y:=by
      apply hδ'
      simp [Metric.mem_ball,v,abs_of_pos h₁]
      rw [←abs_mul,abs_of_pos h₂]
      unfold gauge at hc;constructor <;>linarith only [hc,h₁,h₂]
    have hd':a.σ t*a.Rg i α s (z u)<0:=by
      have he:=hsub (show (s,v)∈X ×ˢ Y from ⟨hs,hv⟩)
      change a.σ t*a.Rg i α s (a.restore i α (a.wall (z u),α*gap i (z u)))<0 at he
      rwa [a.entry hi hn] at he
    have hj:=hh.gaps hp
    linarith only [mul_neg_of_neg_of_pos hd' h₁,mul_neg_of_pos_of_neg he (mul_neg_of_pos_of_neg hj.1 hj.2),
      congrArg (fun r=>a.σ t*r) hd]
  exact fun p hp=>hc.trans (hr hp)
end Passive
end Sheet
end Chambers.Sct.Inlet
