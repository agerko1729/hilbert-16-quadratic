import LagunaWake261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Lagoon (Sec)
variable {a b:Sheet} {c:Sec}
def Ice (a:Sheet):=a.Side ∧ a.sign<0 ∧ Hopf.Clean (a.F 0) 0
def Flue (f:Coeff):=∃a:Sheet,a.Ice ∧ a.aimed f
theorem Ice.ready (h:a.Ice):Hopf.available (a.F 0):=Node.Elliptic.clean_available h.2.2 (h.1.1.attracts h.2.1)
theorem Ice.limit (h:a.Ice) (hf:∃ᶠ b in 𝓝 a,b.aimed f):a.aimed f:=by
  obtain ⟨g,hg⟩:=h.ready.exists (a.mark _).1 (a.mark _).2.1
  obtain ⟨_,h₁,h₂⟩:=(hf.and_eventually (aimed.near hg)).exists
  exact hg.prepend (h₁.join h₂)
theorem chelm:Continuous helm:=by unfold helm arm ω;fun_prop
theorem Side.near (h:a.Side):∀ᶠ b in 𝓝 a,b.Side:=by
  have hv:Continuous v:=continuous_snd.fst
  have hw:Continuous w:=continuous_snd.snd
  exact (valid_near h.good).and ((hv.continuousAt.eventually_lt_const h.split.1).and
    ((hw.continuousAt.eventually_const_lt h.split.2.1).and (hw.continuousAt.eventually_lt_const h.split.2.2)))
theorem Plateau.live (h:a.Plateau):a.helm.Live:=⟨h.wp,h.wn.ne,Real.sqrt_pos.mpr h.pos⟩
theorem Side.match_helm (h:a.Side):∃H:Sec→Sheet,Tendsto H (𝓝 a.helm) (𝓝 a) ∧
    ∀ᶠ e in 𝓝 a.helm,(H e).Side ∧ (H e).helm=e:=by
  obtain ⟨L,hL,hg⟩:=Rectangle.match_near (t:=0) h.good
  have hv:Tendsto Sec.rect (𝓝 a.helm) (𝓝 (a.F 0)):=h.rect ▸ h.live.rect_cont.tendsto
  let H:=L ∘ Sec.rect
  have he:Tendsto H (𝓝 a.helm) (𝓝 a):=hL.comp hv
  refine ⟨H,he,?_⟩
  filter_upwards [he.eventually h.near,hv.eventually hg,h.live.stays] with e ha hu hh
  have hz:(H e).F 0=e.rect:=hu _ _ _ _ _ rfl
  have ht:=ha.good.root (hz.symm ▸ hh.stop)
  simp only [poles,Sheet.point,sub_sub_cancel,mem_insert_iff,mem_singleton_iff] at ht
  have hk:e.r=(H e).w:=by
    rcases ht with hk|hk|hk|hk
    · exact (hh.2.1 hk).elim
    · exact ((hh.1.trans_eq hk).not_gt ha.un).elim
    · exact ((hh.1.trans_eq hk).not_gt ha.split.1).elim
    exact hk
  refine ⟨ha,?_⟩;rw [helm,←hk];exact hh.arm_eq hz
theorem Side.control (h:a.Side) (hs:a.sign<0):a.v< -1 ∧ a.q<1/2:=by
  have hu:1/(1-a.v)≤a.V:=by
    unfold V
    have hw:1<1/(1-a.w):=(lt_div_iff₀ (sub_pos.mpr h.2.2.2)).mpr (by linarith only [h.2.2.1])
    linarith only [hw,one_div_pos.mpr (sub_pos.mpr (h.un.trans one_pos))]
  have hv:=hu.trans_lt (show a.Heart from ⟨h.good,h.split,hs⟩).zero
  rw [div_lt_iff₀ (sub_pos.mpr (h.split.1.trans one_pos))] at hv
  refine ⟨by linarith only [hv],?_⟩
  have hp:a.P<a.B:=by unfold P B;linarith only [mul_neg_of_pos_of_neg h.good.1.1 (h.stair.neg h.good hs.le)]
  unfold Sheet.sign Z at hs
  apply lt_of_mul_lt_mul_left _ h.good.leading.le
  linarith only [hs,mul_pos (add_pos h.good.leading h.bp) h.stair.sum,mul_lt_mul_of_pos_right hp h.good.1.1]
structure Glacier (a:Sheet) (c:Sec) (f:Coeff):Prop where
  ice:a.Ice
  aim:a.aimed f
  fiber:c.Fiber a.helm
  low:c.α^2≤a.helm.α^2
  time:a.helm.d≤c.d
  merit:a.helm.model.first≤c.model.first
theorem Glacier.extend (h:a.Glacier c f):∃b:Sheet,b.Glacier c f ∧ a.helm.α^2<b.helm.α^2:=by
  let e:=a.helm
  have hp:0<e.P:=h.ice.1.good.leading
  have hl:e.Live:=h.ice.1.live
  obtain ⟨H,ht,hm⟩:=h.ice.1.match_helm
  have hk:=(h.ice.1.free h.ice.2.1).mpr h.ice.2.2
  have hv:Tendsto e.arc (𝓝 0) (𝓝 e.model):=(e.arc0 hp.ne') ▸ (hl.derivative hp.ne').continuousAt.tendsto
  have hf:0<e.strength:=h.ice.1.pressure (h.ice.1.anchor (h.ice.1.cold h.ice.2.1))
  have ha:=Lagoon.less_left (hl.grows hp.ne') (mul_pos hf (by positivity))
  have hb:Tendsto e.bend (𝓝 0) (𝓝 e):=by simpa only [hl.bend0 hp.ne'] using (hl.bend_cont hp.ne').tendsto
  have h₁:∀ᶠ t in 𝓝[<] (0:ℝ),let b:=H (e.bend t); b.Glacier c f ∧ a.helm.α^2<b.helm.α^2:=by
    filter_upwards [self_mem_nhdsWithin,(hb.eventually hm).filter_mono nhdsWithin_le_nhds,ha,
      (hl.partner hp.ne').filter_mono nhdsWithin_le_nhds,
      (hv.eventually (Lagoon.free_near hk)).filter_mono nhdsWithin_le_nhds,
      ((ht.comp hb).eventually h.aim.near).filter_mono nhdsWithin_le_nhds,
      Lagoon.less_left (hl.du hp.ne') zero_lt_one] with t hs hh ha hd hv' hf' he'
    let b:=H (e.bend t)
    have hi:b.Side:=hh.1
    have hj:b.helm=e.bend t:=hh.2
    have hy:b.helm.model=e.arc t:=by rw [hj,hd.2.2]
    have hz:b.helm.α=e.Z t:=by
      rw [hj,Sec.α,show (e.bend t).ω=(1-(e.bend t).r)/e.Z t from rfl]
      have hw:=sub_ne_zero.mpr hd.1.2.1.symm
      by_cases hk:e.Z t=0
      · simp [hk]
      field_simp
    have hu:a.helm.α^2<b.helm.α^2:=by rw [hz];exact hl.fatter hp hs
    have hx:b.helm.d<a.helm.d:=(congrArg Base.d hy).trans_lt (he'.trans_eq e.u0)
    have hn:b.helm.model.first<e.model.first:=by rw [hy];exact ha.trans_eq (congrArg Base.first (e.arc0 hp.ne'))
    have hg:=hn.trans hk.2
    have hc:b.sign<0:=hi.sign.mp hg
    rw [←hy] at hv'
    exact ⟨⟨⟨hi,hc,(hi.free hc).mp (hv' (hi.harbor hc) hg)⟩,hf',h.fiber.trans (hj.symm ▸ hd.2.1),
      h.low.trans hu.le,hx.le.trans h.time,hn.le.trans h.merit⟩,hu⟩
  obtain ⟨t,hh⟩:=h₁.exists;exact ⟨_,hh⟩
end Sheet
end Chambers.Sct.Inlet
