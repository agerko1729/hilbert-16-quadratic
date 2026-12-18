import ShoalRunwaySplit261

/-! Continuous shooting along the family
    of midpoint launches between the two
    local saddle graphs. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
namespace Spectacle
variable {p:Board v c} {b:Spectacle v p} {w:Site} {x:Plane} {L M R:ℝ}

variable {t T:ℝ}
theorem mid_at (h:b.Band w) (ht:(p.spot w).2.2-t∈Icc b.l (p.spot w).2.2):ContinuousAt (b.mid w) t:=
  (h.middle_reg ht).comp (f:=fun t:ℝ=>(p.spot w,t)) (x:=t) (continuousAt_const.prodMk continuousAt_id)
theorem mid_at_v (h:b.Band v) (ht:(p.spot v).2.2-t∈Icc b.l (p.spot v).2.2):
    ContinuousAt (fun z:LaunchSite=>b.mid z.1 z.2) (v,t):=by
  have hc:ContinuousAt (fun z:LaunchSite=>(p.spot z.1,z.2)) (v,t):=
    (p.analytic_spot.continuousAt.comp (f:=Prod.fst) (x:=(v,t)) continuousAt_fst).prodMk continuousAt_snd
  exact (h.middle_reg ht).comp (f:=fun z:LaunchSite=>(p.spot z.1,z.2)) (x:=(v,t)) hc
def Young (b:Spectacle v p) (L M R:ℝ) (P:Set Plane) (w:Site) (t:ℝ):=
  b.l<(p.spot w).2.2-t ∧ b.Zone L M R w (b.mid w t) ∧ b.mid w t∈P

theorem young {P:Set Plane} (hp:P∈𝓝 (p.S.a v)) (hl:0<L) (hr:0<R):
    ∃ T>0,∀ᶠ w in 𝓝 v,∀ t∈Ioc 0 T,b.Young L M R P w t:=by
  have h:=b.near.self_of_nhds
  have ht:ContinuousAt (fun z:LaunchSite=>b.mid z.1 z.2) (v,0):=mid_at_v h (by simp [h.high.le])
  have hm:b.mid v 0=p.S.a v:=h.middle_zero
  have hk:Tendsto (fun z:LaunchSite=>(z.1,b.mid z.1 z.2)) (𝓝 (v,0)) (𝓝 (v,p.S.a v)):=by
    rw [←hm];exact continuousAt_fst.prodMk ht
  have hg:∀ᶠ z in 𝓝 ((v,0):LaunchSite),0<z.2 → b.Young L M R P z.1 z.2:=by
    filter_upwards [hk.eventually (b.near_zone (M:=M) hl hr),hk.snd_nhds.eventually_mem hp,
      ht.snd.eventually_const_lt (show b.l<(b.mid v 0).2 by rw [hm];exact h.high),
      continuousAt_fst.eventually b.near] with z h₀ hp hh hb he
    exact ⟨hh,h₀ (hb.middle he hh),hp⟩
  obtain ⟨T,hT,hh⟩:=Ascend.Motion.duration hg
  refine ⟨T,hT,hh.mono ?_⟩
  exact fun _ h _ ht=>h _ ⟨ht.1.le,ht.2⟩ ht.1

namespace Signal.Uniform
variable {s:b.Signal} (h:s.Uniform L M R w)
include h
theorem regular (hz:b.Zone L M R w x):ContinuousAt (s.jump w) x:=by
  obtain ⟨⟨i⟩,⟨j⟩⟩:=h.shots hz
  have hi:=i.down _ (left_mem_Ico.mpr i.pos)
  have hj:=j.down _ (left_mem_Ico.mpr j.pos)
  rw [i.left] at hi
  rw [j.left] at hj
  have hm:=h.band.op hz.1
  have hn:=h.band.ip hz.1
  have ha:=h.band.forward.smooth_shore (b.B.sends hz.1) hi
  have he:=h.band.backward.smooth_shore (b.B.pulls hz.1) hj
  have hf:ContinuousAt (b.a w) x:=(h.band.smooth (hm.all _ (right_mem_Icc.mpr hm.pos.le)).1).1.comp
    (f:=b.B.os b.κ b.N (p.spot w) b.l) (x:=x) ha
  have hg:ContinuousAt (b.e w) x:=(h.band.smooth (hn.all _ (right_mem_Icc.mpr hn.pos.le)).1).2.comp
    (f:=b.B.is' b.κ b.N (p.spot w) b.l) (x:=x) he
  exact ((h.all _ ⟨hz.2.1.1.le,hz.2.1.2⟩).yreg.comp (f:=fun x=>(w,b.a w x)) (x:=x)
    (continuousAt_const.prodMk hf)).sub ((h.all _ ⟨hz.2.2.1.1.le,hz.2.2.1.2⟩).zreg.comp
      (f:=fun x=>(w,b.e w x)) (x:=x) (continuousAt_const.prodMk hg))

theorem initial (hh:0<R):Tendsto (s.jump w ∘ b.mid w) (𝓝[>] 0) (𝓝 (-p.gap w)):=by
  have ht:ContinuousAt (b.mid w) 0:=mid_at h.band (by simp [h.band.high.le])
  have hm:b.mid w 0=(p.spot w).2:=h.band.middle_zero
  have hi:Tendsto (b.mid w) (𝓝[>] 0) (𝓝 (p.spot w).2):=by rw [←hm];exact ht.tendsto.mono_left nhdsWithin_le_nhds
  have hs:∀ᶠ t in 𝓝[>] (0:ℝ),b.mid w t∈b.V w:=by
    filter_upwards [eventually_mem_nhdsWithin,hi.snd_nhds.eventually_const_lt h.band.high] with t ht hh
    exact h.band.middle ht hh
  have he:=h.band.smooth (x:=(p.spot w).2) (right_mem_Icc.mpr h.band.high.le)
  have hf:=he.1.tendsto.comp hi
  have hg:=he.2.tendsto.comp hi
  rw [h.band.zeros.1] at hf
  rw [h.band.zeros.2] at hg
  have hi:Tendsto (fun t=>b.a w (b.mid w t)) (𝓝[>] 0) (𝓝 0):=
    squeeze_zero' (hs.mono fun _ hx=>(h.band.out_range hx).1.le) (hs.mono fun _ hx=>(h.band.out_range hx).2) hf
  have hj:Tendsto (fun t=>b.e w (b.mid w t)) (𝓝[>] 0) (𝓝 0):=
    squeeze_zero' (hs.mono fun _ hx=>(h.band.in_range hx).1.le) (hs.mono fun _ hx=>(h.band.in_range hx).2) hg
  have hk:=h.all _ (left_mem_Ico.mpr hh)
  rw [←h.level,neg_sub]
  exact (hk.yreg.tendsto.comp (tendsto_const_nhds.prodMk_nhds hi)).sub
    (hk.zreg.tendsto.comp (tendsto_const_nhds.prodMk_nhds hj))

theorem emit {P:Set Plane} (ht:0<T) (hr:0<R) (hs:∀ t∈Ioc 0 T,b.Young L M R P w t)
    (hg:0<p.gap w) (he:0<s.jump w (b.mid w T)):∃ G,(decode w).field.PeriodicOrbit G ∧ (G∩P).Nonempty:=by
  obtain ⟨t,ht,hh⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 T from Ioo_mem_nhdsGT ht).and
    ((h.initial hr).eventually_lt_const (neg_neg_of_pos hg))).exists
  have hc:ContinuousOn (s.jump w ∘ b.mid w) (Icc t T):=by
    intro y hy
    have hz:=hs _ ⟨ht.1.trans_le hy.1,hy.2⟩
    exact ((h.regular hz.2.1).comp (mid_at h.band ⟨hz.1.le,sub_le_self _ (ht.1.trans_le hy.1).le⟩)).continuousWithinAt
  obtain ⟨z,hz,he⟩:=intermediate_value_Icc ht.2.le hc ⟨hh.le,he.le⟩
  have hx:=hs _ ⟨ht.1.trans_le hz.1,hz.2⟩
  obtain ⟨G,hG,hz⟩:=h.cycle hx.2.1 he
  exact ⟨G,hG,_,hz,hx.2.2⟩
end Signal.Uniform
end Spectacle

end Chambers.Sct.Jump.Shoal
