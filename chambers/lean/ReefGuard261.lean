import ReefStable261
import ReefLens261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
open FourCycles.Focus.General (mode D4 F6 order)
theorem Domain.jet (h:z∈Domain i): ∃ P:LyapOrder (field (G (axis z))) mark 4,0<P.c*i.s:=by
  have hd:D4 (mode (field (G (axis z))) mark)=0:=
    (mul_eq_zero.mp (Domain.home h).zeroth).resolve_left (by norm_num)
  have hv:=Domain.second h
  have ht:= (Domain.home h).flat
  let P:=order ht (F6 _ hd) (left_ne_zero_of_mul hv.ne')
  refine ⟨P,?_⟩
  change 0<_*Hopf.second (G (axis z)) mark*i.s
  rw [mul_assoc]
  have hh:=ht.wpos
  exact mul_pos (by positivity) hv
theorem Domain.guarded (hz:z∈Domain i):∀ᶠ w in 𝓝 (axis z),w.1∈Domain i → 0<w.2.2*i.s →
    Roof (place w) mark ∧ 0<(place w).C ∧ tr (G w) mark≠0:=by
  have h:=Domain.home hz
  have hc:ContinuousAt (fun w:Site=>rise w) (axis z):=by
    exact (continuous_apply (5:Fin 12)).continuousAt.comp h.reg.continuousAt
  have hu:Continuous u:=by unfold u;fun_prop
  have hn:∀ᶠ w in 𝓝 (axis z),i=Kind.right → u w<0:=by
    by_cases he:i=Kind.right
    · subst i
      have hh:u (axis z)<0:=by rw [up];exact hz.2.2.2.2.1
      exact (hu.continuousAt.eventually_lt_const hh).mono fun _ ht _=>ht
    exact Eventually.of_forall fun _ hi=>(he hi).elim
  filter_upwards [h.stable,hc.eventually_const_lt (Domain.positive hz),hn] with w h hc hn hd ht
  have he:0≤(Tests.chart (place w)).score:=by
    rw [h.score];exact mul_nonneg (Domain.basic hd).2.2.2.1 (sq_nonneg _)
  have hh:tr (G w) mark≠0:=(speed _).trans_ne (left_ne_zero_of_mul ht.ne')
  refine ⟨⟨h.lo,h.hi,he,one_pos,one_pos,?_⟩,hc,hh⟩
  intro hb
  change 0<tr (G w) mark
  rw [speed]
  by_cases hr:i=Kind.right
  · have he:=div_neg_of_pos_of_neg h.t (hn hr)
    change 0<T w.1/u w-T w.1 at hb
    linarith only [hb,h.t,he]
  have hg:i.s=1:=by cases i <;> simp_all [Kind.s]
  simpa [hg] using ht
end Chambers.Rock.Reef