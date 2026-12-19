import LagoonHighland261

/-! The lower-saddle square cannot touch the simultaneous
    passive collision and secant wall. The root gap closes
    to first order while the squared alignment closes to second order. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Sec
variable (c:Sec)
def tangent (t:ℝ):=c.q+(1-c.q)*c.root t
def side (t:ℝ):=(c.sumAt t-2)*c.tangent t-2*(1-c.root t)
def kink(t:ℝ):=(c.side t)^2-(c.tangent t)^2*c.gapAt t
variable {c} {w:ℝ}
theorem Roots.no_kink (h:c.Roots w w) (he:c.Live) (hq:c.q∈Ioo 0 1) (hw:1<w) (hd:0≤c.d)
    (hs:(w-1)*(c.q+(1-c.q)*c.r)=1-c.r):∀ᶠ t in 𝓝 (0:ℝ),¬(0<c.gapAt t ∧ 0≤c.kink t):=by
  have hp:0<c.P:=by unfold P;linarith only [hq.1]
  obtain ⟨hj,hl⟩:=h.lower he hq.1 hw hw hd
  obtain ⟨hu,hv⟩:=Roots.take he hp.ne' h he c.self c.z0 hq.1.ne'
  have hh:c.gapAt 0=0:=by rw [gapAt,hu,hv];ring
  have hg:HasDerivAt c.gapAt (4*((w-1)*c.sp-c.jp)) 0:=by
    refine ((((he.ds hp.ne').sub_const 2).fun_pow 2).fun_sub ((he.dj hp.ne' hq.1.ne').const_mul 4)).congr_deriv ?_
    rw [hu];ring
  have ht:0<c.tangent 0:=by rw [tangent,he.r0 hp.ne'];exact add_pos hq.1 (mul_pos (sub_pos.mpr hq.2) he.1)
  have hc:c.side 0=0:=by rw [side,hu,tangent,he.r0 hp.ne'];linarith only [hs]
  have hk:c.kink 0=0:=by simp [kink,hh,hc]
  have ha:HasDerivAt c.tangent _ 0:=((he.dr hp.ne').const_mul (1-c.q)).const_add c.q
  have hb:HasDerivAt c.side _ 0:=(((he.ds hp.ne').sub_const 2).fun_mul ha).fun_sub (((he.dr hp.ne').const_sub 1).const_mul 2)
  have hd':HasDerivAt c.kink (4*(c.tangent 0)^2*(c.jp-(w-1)*c.sp)) 0:=by
    refine ((hb.fun_pow 2).fun_sub ((ha.fun_pow 2).fun_mul hg)).congr_deriv ?_
    rw [hc,hh];ring
  have hy:0<c.jp-(w-1)*c.sp:=sub_pos.mpr ((mul_neg_of_pos_of_neg (sub_pos.mpr hw) hj).trans hl)
  filter_upwards [eventually_nhdsWithin_iff.mp (less_left hd' (by positivity)),
    eventually_nhdsWithin_iff.mp (h.ceiling he hq.1 hw hd)] with t h₁ h₂ hv
  rcases lt_trichotomy t 0 with hs|rfl|hs
  · exact ((h₁ hs).trans_eq hk).not_ge hv.2
  · exact hv.1.ne' hh
  exact hv.1.not_gt (h₂ hs)
theorem witness {e:Sec} {i w:ℝ} (h:c.Live) (he:e.Live) (hv:e.Roots i w)
    (hq:c.q∈Ioo 0 1) (ht:c.Fiber e) (hi:i<w) (hp:1-e.r≤(i-1)*(e.q+(1-e.q)*e.r)):
    0<c.gapAt (c.time e) ∧ 0≤c.kink (c.time e):=by
  have hk:0<c.P:=by unfold P;linarith only [hq.1]
  have hz:=h.tz hk.ne' e
  have hr:c.root (c.time e)=e.r:=congrArg Sec.r (ht.bend_eq hk.ne' hz he)
  obtain ⟨hu,hw⟩:=Roots.take h hk.ne' hv he ht hz hq.1.ne'
  have hs:c.gapAt (c.time e)=(w-i)^2:=by rw [gapAt,hu,hw];ring
  refine ⟨hs.symm ▸ sq_pos_of_pos (sub_pos.mpr hi),?_⟩
  have hm:0<c.tangent (c.time e):=by rw [tangent,hr];exact add_pos hq.1 (mul_pos (sub_pos.mpr hq.2) he.1)
  have heq:c.tangent (c.time e)*(w-i)≤c.side (c.time e):=by
    rw [side,hu,hr,tangent,hr,←ht.1];linarith only [hp]
  rw [kink,hs,←mul_pow]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (mul_pos hm (sub_pos.mpr hi)).le heq _)
end Lagoon.Sec
namespace Lagoon.Tank
variable {X:Tank} {c:Sec}
theorem Rope.lowers (h:X.Rope false c) (hr:X.r false≠1):X.sheet.σ 0≤0:=by
  have hp:X.r false<1:=lt_of_le_of_ne h.low hr
  exact nonpos_of_mul_nonneg_right h.s (sub_neg.mpr (hp.trans_le h.high))
theorem Rope.cross (h:X.Rope false c) (hn:X.r false≠1) (hq:c.q∈Ioo 0 1)
    (ht:X.i false=X.w) (hh:∃ᶠ Y in 𝓝 X,Y.Sail false c):X.sheet.σ 0<0:=by
  refine (h.lowers hn).lt_of_ne ?_
  intro hs
  let e:=X.arm false
  have hp:c.P≠0:=by unfold Sec.P;linarith only [hq.1]
  have he:=h.lock hn hp
  have hv:=h.live hn
  have hi:=h.roots he
  rw [ht] at hi
  have ho:e.q∈Ioo 0 1:=he.fiber.1.symm ▸ hq
  have hc:(X.w-1)*(e.q+(1-e.q)*e.r)=1-e.r:=by
    rw [Sheet.sigma] at hs
    change 1-e.r-(X.i false-1)*(e.q+(1-e.q)*e.r)=0 at hs
    rw [ht] at hs;linarith only [hs]
  have hm:=hi.no_kink hv ho (h.distinct hn).2.1 (he.d.symm ▸ h.d) hc
  have hf:Tendsto (fun Y:Tank=>e.time (Y.arm false)) (𝓝 X) (𝓝 0):=by
    have hd:ContinuousAt (fun Y:Tank=>e.time (Y.arm false)) X:=(hv.ct e).comp_of_eq ((carm false).continuousAt (x:=X)) rfl
    simpa only [show e.time (X.arm false)=0 from e.time0] using hd.tendsto
  obtain ⟨Y,hy,hY⟩:=(hh.and_eventually (hf.eventually hm)).exists
  have hy':=hy.rope.lowers hy.live.2.1
  rw [Sheet.sigma] at hy'
  exact hY (Sec.witness hv hy.live hy.site.roots ho (he.fiber.reverse.trans hy.fiber)
    hy.site.rates.2.2.2.1 (sub_nonpos.mp hy'))
end Lagoon.Tank
end Chambers.Sct.Inlet
