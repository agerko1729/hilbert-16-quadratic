import LagoonWake261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Sec
variable {c:Sec}
namespace Live
variable (h:c.Live)
include h
theorem tilt_cont:ContinuousAt α c:=by have ht:=h.2.2.ne';unfold α ω r at *;fun_prop
theorem d_cont:ContinuousAt d c:=by have ht:=h.1.ne';have hu:=h.tilt_cont;unfold d r q β at *;fun_prop
theorem model_cont:ContinuousAt model c:=by
  have ht:=h.1.ne';have hu:=h.tilt_cont;have hv:=h.d_cont
  unfold model C B A idx m r q at *;fun_prop
theorem rect_cont:ContinuousAt rect c:=by
  have ht:=h.1.ne';have hu:=h.nm
  have hv:ContinuousAt m c:=by unfold m r at *;fun_prop
  have hk:ContinuousAt Sec.last c:=by unfold Sec.last r q ω β at *;fun_prop
  unfold rect Rectangle.R
  apply continuousAt_pi.mpr
  intro j;fin_cases j <;>simp [q,ω,β]<;>fun_prop
theorem stop:vel c.rect (Sheet.point c.r)=0:=by
  simpa only [h.peg,add_zero] using forward h.push (show vel c.model.W (1,0)=0 from (SecWeak.other ..).1)
theorem arm_eq {a:Sheet} (he:a.F 0=c.rect):a.arm c.r=c:=by
  have hq:a.q=c.q:=congrFun he 3
  have hb:a.B+0=c.β+0:=congrFun he 4
  have hv: -1-0-a.Δ= -1-0-c.ω^2:=congrFun he 2
  have ha:a.ω=c.ω:=by rw [Sheet.ω,show a.Δ=c.ω^2 by linarith only [hv],Real.sqrt_sq h.2.2.le]
  exact Prod.ext (Prod.ext hq rfl) (Prod.ext ha (add_right_cancel hb))
end Live
end Lagoon.Sec

namespace Lagoon.Tank
variable {X:Tank} {c:Sec} {b:Bool}
theorem Sail.raft (h:X.Sail b c):∃H:Sec→Tank,Tendsto H (𝓝 (X.arm b)) (𝓝 X) ∧
    ∀ᶠ e in 𝓝 (X.arm b),(H e).chosen b ∧ (H e).arm b=e ∧ (H e).z=e.α ∧ (H e).d=e.d:=by
  obtain ⟨L,hL,hg⟩:=Rectangle.match_near (t:=0) h.site.good
  have hv:Tendsto Sec.rect (𝓝 (X.arm b)) (𝓝 (X.sheet.F 0)):=h.site.rect ▸ h.live.rect_cont.tendsto
  let H:Sec→Tank:=fun e=>(L e.rect,(e.α,e.d))
  have he:Tendsto H (𝓝 (X.arm b)) (𝓝 X):=by
    have hf:=((hL.comp hv).prodMk_nhds (h.live.tilt_cont.tendsto.prodMk_nhds h.live.d_cont.tendsto))
    rw [h.z,h.d] at hf
    exact hf
  have hr:Tendsto Sec.r (𝓝 (X.arm b)) (𝓝 (X.r b)):=(continuous_snd.comp continuous_fst).tendsto _
  refine ⟨H,he,?_⟩
  filter_upwards [he.eventually h.site.near,hv.eventually hg,h.live.stays,
    (hr.sub (((ci b).tendsto X).comp he)).eventually (eventually_ne_nhds (sub_ne_zero.mpr h.site.rates.2.2.2.2.1)),
    (hr.sub ((cw.tendsto X).comp he)).eventually (eventually_ne_nhds (sub_ne_zero.mpr h.site.rates.2.2.1.ne))]
    with e ha hu hh hi hw
  have hz:(H e).sheet.F 0=e.rect:=hu _ _ _ _ _ rfl
  have ht:=ha.good.root (hz.symm ▸ hh.stop)
  rw [ha.poles] at ht
  simp only [Sheet.point,sub_sub_cancel,mem_insert_iff,mem_singleton_iff] at ht
  have hk:e.r=(H e).r b:=by
    rcases ht with hk|hk|hk|hk
    · exact (hh.2.1 hk).elim
    · exact hk
    · exact (hi (sub_eq_zero.mpr hk)).elim
    exact (hw (sub_eq_zero.mpr hk)).elim
  refine ⟨ha,?_,rfl,rfl⟩
  rw [arm,←hk];exact hh.arm_eq hz
theorem Sail.float (h:X.Sail b c):let e:=X.arm b
    ∃H:ℝ→Tank,Tendsto H (𝓝 0) (𝓝 X) ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      (H t).chosen b ∧ (H t).Lock b c ∧ ((H t).arm b).model=e.arc t ∧ (H t).z=e.Z t ∧ (H t).d=e.U t:=by
  intro e
  have hp:e.P≠0:=h.site.good.leading.ne'
  obtain ⟨L,hl,hx⟩:=h.raft
  have ht:Tendsto e.bend (𝓝 0) (𝓝 e):=by simpa only [h.live.bend0 hp] using (h.live.bend_cont hp).tendsto
  refine ⟨L ∘ e.bend,hl.comp ht,?_⟩
  filter_upwards [h.live.partner hp,ht.eventually hx] with t he hk
  dsimp only [Function.comp_apply]
  have hz:(e.bend t).α=e.Z t:=by
    have hv:1-(e.bend t).r≠0:=sub_ne_zero.mpr he.1.2.1.symm
    rw [Sec.α,show (e.bend t).ω=(1-(e.bend t).r)/e.Z t from rfl]
    by_cases hj:e.Z t=0
    · simp [hj]
    field_simp
  have hd:(e.bend t).d=e.U t:=congrArg Base.d he.2.2
  refine ⟨hk.1,?_,?_,hk.2.2.1.trans hz,hk.2.2.2.trans hd⟩
  · constructor <;>rw [hk.2.1]
    · exact h.fiber.trans he.2.1
    · exact hk.2.2.1.symm
    exact hk.2.2.2.symm
  rw [hk.2.1];exact he.2.2
end Lagoon.Tank
end Chambers.Sct.Inlet
