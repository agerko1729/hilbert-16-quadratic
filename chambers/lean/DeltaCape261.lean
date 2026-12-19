import DeltaGuard261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
theorem flip_cont:Continuous flip:=by unfold flip;fun_prop
theorem Basis.Z_along (h:Basis v) (d:ℝ):ContinuousAt (fun z=>Z z (d*e z)) v:=by
  have hb:ContinuousAt (fun z=>B (flip z)) v:=h.reverse.rates.2.1.comp flip_cont.continuousAt
  have hh:ContinuousAt H v:=by fun_prop
  exact (((h.rates.2.1.add hb).neg.div (continuousAt_const.mul hh) (mul_pos two_pos h.lo).ne').mul
    ((continuousAt_const.sub ((continuousAt_const.mul continuousAt_snd).div h.rates.1
      (zero_lt_one.trans h.size).ne')).pow 2))
theorem Basis.cape (h:Basis v) (he:e v=0) (hr:r v=0):
    ∀ᶠ w in 𝓝 v,0<e w→ ∀ l u,¬Nonempty (Ring w l u):=by
  obtain ⟨s,hs,hh,hs'⟩:=h.power he
  obtain ⟨U,M,a,K,hg⟩:=h.draw he hs hs'
  obtain ⟨b,hb,hb'⟩:=h.clearance
  let c:=b/2
  have hc:0<c:=half_pos hb
  let d:=c/(2-Z v 0)
  have hZ:0<2-Z v 0:=by linarith only [h.NZ 0]
  have hd:0<d:=div_pos hc hZ
  obtain ⟨δ,hδ,hδ'⟩:=exists_between (sub_pos.mpr hh)
  obtain ⟨L,hL⟩:=exists_gt (max c ((2*(U+1)+2*((U+1)*(2*(M+1))+c))/δ))
  have hcL:= (max_lt_iff.mp hL).1
  have hL₀:=hc.trans hcL
  have hLL:2*(U+1)+2*((U+1)*(2*(M+1))+c)≤δ*L:=by
    rw [mul_comm δ];exact ((div_lt_iff₀ hδ).mp (max_lt_iff.mp hL).2).le
  have hv:=hg.self_of_nhds
  have ht: -(a*d)<lag v:=by rw [lag,hr,zero_mul];exact neg_neg_of_pos (mul_pos hv.tol.1 hd)
  have hp:∀ᶠ w in 𝓝 v,0<e w → Guide w s U M a K c d:=by
    filter_upwards [hg,hb',h.rates.2.2.2.eventually_const_lt ht,uniform he hs hv.positive hd (lt_min hv.tol.1 hc)] with w hg hb ht hi he
    exact ⟨hg,ht.le,fun y hy=>by unfold c;linarith only [hb y hy],fun y hy=>hi he 0 y (by simpa using hy)⟩
  have hh':flip v=v:=by rw [flip,hr,neg_zero,←hr]
  have hh'':Tendsto flip (𝓝 v) (𝓝 v):=by simpa only [hh'] using flip_cont.tendsto v
  have hC:Continuous (fun w:Space=>s-2*H w):=by fun_prop
  have hD:Continuous (fun w:Space=>d*e w):=by fun_prop
  have hz:Z v 0-1<Z v (d*e v):=by rw [he,mul_zero];linarith
  have hdc:d*e v<1:=by rw [he,mul_zero];exact zero_lt_one
  filter_upwards [hp,hh''.eventually hp,hC.continuousAt.eventually_const_lt hδ',
    hD.continuousAt.eventually_lt_const hdc,(h.Z_along d).eventually_const_lt hz,
    uniform he hs (mul_pos hL₀ hv.positive) hd zero_lt_one] with z hi hj ht hx hz hr he l u hw
  obtain ⟨w⟩:=hw
  let i:=hi he
  let j:=hj he
  have hy:=i.below he hd hc w
  have hu:=i.toBounds.cut he w.i
  have hg:c*e z/u≤rail z 0 s (L*K) u:=by
    rw [rail_mul]
    exact (div_le_self (mul_pos hc he).le w.i.top.le).trans
      (mul_le_mul hcL.le (i.toBounds.low he (zero_lt_one.trans w.i.top) hu.le) he.le hL₀.le)
  have hq:=w.climbs i.basis ⟨hy.le,(hx.trans w.i.top).le⟩ hg
    (fun y hk=>w.control i j he hd hc ht.le hL₀ hLL ⟨hy.trans hk.1,hk.2⟩ hk.1.le)
  have ht:=w.nonpos i.basis he ⟨hy.le,hx.le⟩
  have hm:=hr he 0 (d*e z) (by simp)
  have ha:c*e z/(d*e z)=2-Z v 0:=by unfold d;field_simp
  rw [Ring.excess,ha] at hq
  linarith only [ht,hq,hm,hz]
theorem Basis.silent (h:Basis v) (he:e v=0) (hr:0≤r v):
    ∀ᶠ w in 𝓝 v,0<e w→ ∀ l u,¬Nonempty (Ring w l u):=by
  rcases hr.eq_or_lt with hr|hr
  · exact h.cape he hr.symm
  exact (h.upstream he hr).mono fun _ hw he l u w=>hw he l u ⟨w.some.i⟩
end Chambers.Jetty.Triangle