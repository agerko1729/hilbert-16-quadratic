import ReefKey261
import ReefLive261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
def Quarter (i:Kind):Set Key:={w|w.1∈Domain i ∧ 0<rod w ∧ 0<bias w*i.s ∧ gain w*i.s<0}
theorem convex (i:Kind):Convex ℝ (Quarter i):=by
  intro x hx y hy a b ha hb ht
  have mixed {X Y:ℝ} (h:0<X) (k:0<Y):0<a*X+b*Y:=by
    rcases ha.eq_or_lt with rfl|ha
    · simpa [show b=1 by simpa using ht] using k
    exact add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb k.le)
  refine ⟨Domain.convex i hx.1 hy.1 ha hb ht,mixed hx.2.1 hy.2.1,?_,?_⟩
  · change 0<(a*bias x+b*bias y)*i.s
    linarith only [mixed hx.2.2.1 hy.2.2.1]
  change (a*gain x+b*gain y)*i.s<0
  linarith only [mixed (neg_pos.mpr hx.2.2.2) (neg_pos.mpr hy.2.2.2)]
theorem column (hz:z∈Domain i):point z∈closure {w∈Quarter i|w.1=z}:=by
  let c:ℝ→Key:=fun t=>(z,(t,t*i.s),-t*i.s)
  have hs:c 0=point z:=by simp [c,point]
  have ht:Tendsto c (𝓝[>] 0) (𝓝 (point z)):=by
    rw [←hs];exact ((show Continuous c from by unfold c;fun_prop).tendsto _).mono_left nhdsWithin_le_nhds
  apply mem_closure_iff_frequently.mpr (ht.frequently (Eventually.frequently ?_))
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  refine ⟨⟨hz,ht,?_,?_⟩,rfl⟩
  · change 0<t*i.s*i.s
    rwa [mul_assoc,←pow_two,i.unit,mul_one]
  change -t*i.s*i.s<0
  rw [mul_assoc,←pow_two,i.unit,mul_one];exact neg_neg_of_pos ht
theorem clos (hz:z∈Domain i):point z∈closure (Quarter i):=
  closure_mono (show {w∈Quarter i|w.1=z}⊆Quarter i from fun _ h=>h.1) (column hz)
namespace Solve
variable {H:Guide z} (s:Solve H)
def view (w:Key):=lift (w,s.e w)
theorem init:s.view (point z)=center z:=by unfold view;rw [s.value];exact begin
theorem vel:ContDiffAt ℝ 1 s.view (point z):= (lift_reg.of_le le_top).contDiffAt.comp _ (contDiffAt_id.prodMk s.reg)
theorem enter:Tendsto s.view (𝓝 (point z)) (𝓝 (center z)):=by rw [←s.init];exact s.vel.continuousAt
theorem shoots (hz:z∈Domain i):∀ᶠ w in 𝓝 (point z),w∈Quarter i → Strikes i (s.view w):=by
  filter_upwards [s.test,s.enter.eventually (formula (Domain.home hz) (Domain.away hz) H)] with w he hh hw
  have hc:0<rod w^2:=sq_pos_of_pos hw.2.1
  have ht:0<(s.view w).2*i.s:=by
    change 0<rod w^2*bias w*i.s
    rw [mul_assoc];exact mul_pos hc hw.2.2.1
  refine ⟨hw.1,hw.2.1,ht,?_⟩
  rw [hh.2 hw.2.1]
  have hu:(s.view w).2+(s.view w).1.2^2*pitch (gap H) (s.view w)=rod w^2*gain w:=by
    change rod w^2*bias w+rod w^2*pitch (gap H) (s.view w)=_
    change pitch (gap H) (s.view w)+bias w-gain w=0 at he
    linear_combination rod w^2*he
  rw [hu,mul_assoc,mul_assoc (rod w^2)]
  exact mul_neg_of_pos_of_neg (mul_pos hw.2.1 hh.1) (mul_neg_of_pos_of_neg hc hw.2.2.2)
end Solve
end Lens
end Chambers.Rock.Reef