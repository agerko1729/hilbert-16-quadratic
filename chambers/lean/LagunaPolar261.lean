import LagunaGlacier261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Lagoon (Sec)
variable {a b:Sheet} {c:Sec}
def panelSea (c:Sec):Set Sheet:=({c.q} ×ˢ Icc (-1/(c.q*c.α^2)) (-(1/3))) ×ˢ
  (Icc (-1/(c.q*c.α^2)) (-(1/3)) ×ˢ Icc (c.α/c.d) (1-c.q*c.α^2)) ∩ {a|a.u≤a.v}
theorem compact_panelSea (c:Sec):IsCompact (panelSea c):=by
  exact ((isCompact_singleton.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le continuous_fst.snd continuous_snd.fst)
theorem Side.fit (h:a.Side) (hv:a.P*a.v+a.B<0) (hq:c.q=a.q) (hz:0<c.α) (hu:c.α^2≤a.helm.α^2) (hd:a.helm.d≤c.d):
    a∈panelSea c:=by
  have ha:1≤a.B:=by
    unfold B
    linarith only [mul_nonneg h.good.1.1.le (show 0≤1-a.u-a.v-a.w by linarith only [h.un,h.split.1,h.split.2.2])]
  have hb:a.v≤ -(1/3):=by
    have hm:=mul_le_mul_of_nonpos_right (show a.P≤3 by unfold P;linarith only [h.good.1.2]) h.split.1.le
    linarith only [hu,ha,hv,hm]
  have he:0<c.q:=hq.symm ▸ h.good.1.1
  have hg:0<c.q*c.α^2:=mul_pos he (sq_pos_of_pos hz)
  have ht:c.α≤a.helm.α:=by nlinarith only [hu,h.z,hz]
  have hw:=h.split.2.1
  have hk:c.α/c.d≤a.w:=by
    rw [div_le_iff₀ (h.d.trans_le hd)]
    have hy:a.helm.d*a.w=a.helm.α*(a.P*a.w+a.B):=div_mul_cancel₀ _ hw.ne'
    linarith only [hy,ht,mul_le_mul_of_nonneg_right hd hw.le,
      mul_le_mul_of_nonneg_left ha h.z.le,mul_pos (mul_pos h.z h.good.leading) hw]
  have hx:0<1-a.u:=by linarith only [h.un]
  have hy:0<1-a.v:=by linarith only [h.split.1]
  have h₀:a.helm.α^2*(c.q*(1-a.u)*(1-a.v))=1-a.w:=by
    rw [hq,helm,h.ratio,show a.q*(a.u-1)*(a.v-1)=a.q*(1-a.u)*(1-a.v) by ring]
    exact div_mul_cancel₀ _ (mul_pos (mul_pos h.good.1.1 hx) hy).ne'
  have h₁:(c.q*c.α^2)*(1-a.u)≤1-a.w:=by
    linarith only [h₀,mul_le_mul_of_nonneg_right hu (mul_pos (mul_pos he hx) hy).le,
      mul_neg_of_pos_of_neg (mul_pos hg hx) h.split.1]
  have h₂: -1/(c.q*c.α^2)≤a.u:=(div_le_iff₀ hg).mpr (by linarith only [h₁,hw,hg])
  have h₃:a.w≤1-c.q*c.α^2:=by linarith only [h₁,mul_neg_of_pos_of_neg hg h.un]
  exact ⟨⟨⟨hq.symm,h₂,h.good.sorted.1.le.trans hb⟩,⟨h₂.trans h.good.sorted.1.le,hb⟩,hk,h₃⟩,h.good.sorted.1.le⟩
theorem plateau_of (ha:a.Side) (h:b∈panelSea a.helm):b.Plateau:=by
  obtain ⟨⟨⟨hq,_⟩,hv,hw⟩,hu⟩:=h
  change b.q=a.q at hq
  exact ⟨hq.symm ▸ ha.good.1,hu,hv.2.trans_lt (by norm_num),(div_pos ha.z ha.d).trans_le hw.1,
    hw.2.trans_lt (sub_lt_self _ (mul_pos ha.good.1.1 (sq_pos_of_pos ha.z)))⟩
def icebox (a:Sheet) (f:Coeff):Set Sheet:=closure {b|b.Glacier a.helm f}
theorem Ice.freeze (h:a.Ice):icebox a f⊆panelSea a.helm:=by
  apply closure_minimal _ (compact_panelSea a.helm).isClosed
  intro b hk
  exact hk.ice.1.fit (hk.ice.1.anchor (hk.ice.1.cold hk.ice.2.1)) hk.fiber.1.symm h.1.z hk.low hk.time
theorem Plateau.cα (h:a.Plateau):ContinuousAt (fun x:Sheet=>x.helm.α) a:=h.live.tilt_cont.comp chelm.continuousAt
theorem Plateau.cd (h:a.Plateau):ContinuousAt (fun x:Sheet=>x.helm.d) a:=h.live.d_cont.comp chelm.continuousAt
theorem Plateau.cm (h:a.Plateau):ContinuousAt (fun x:Sheet=>x.helm.model) a:=h.live.model_cont.comp chelm.continuousAt
theorem Plateau.cf (h:a.Plateau):ContinuousAt (fun x:Sheet=>x.helm.model.first) a:=by
  have hc:Continuous (fun P:Base=>P.first):=by unfold Base.first Base.a Base.b Base.h Base.d SecWeak.ell;fun_prop
  exact hc.continuousAt.comp h.cm
theorem Plateau.fiber (h:a.Plateau) (hf:∃ᶠ b in 𝓝 a,c.Fiber b.helm):c.Fiber a.helm:=by
  have hk:ContinuousAt (fun x:Sheet=>x.helm.κ) a:=by
    have hc:Continuous Glide.K:=by unfold Glide.K Base.a Base.b;fun_prop
    exact hc.continuousAt.comp h.cm
  have hi:ContinuousAt (fun x:Sheet=>x.helm.I) a:=
    (h.cd.add (hk.mul h.cα)).div ((continuousAt_const.add (h.cα.pow 2)).sqrt) (by positivity)
  have keep (v:Sheet→ℝ) (hc:ContinuousAt v a) (x:ℝ) (he:∃ᶠ b in 𝓝 a,v b=x):v a=x:=by
    by_contra hn;obtain ⟨_,he,hk⟩:=(he.and_eventually (hc.eventually_ne hn)).exists;exact hk he
  exact ⟨keep _ continuous_fst.fst.continuousAt _ (hf.mono fun _ h=>h.1),
    keep _ hk _ (hf.mono fun _ h=>h.2.1),keep _ hi _ (hf.mono fun _ h=>h.2.2)⟩
theorem Plateau.bound_first (h:a.Plateau) (hf:∃ᶠ b in 𝓝 a,b.helm.model.first≤c.model.first):a.helm.model.first≤c.model.first:=by
  by_contra! he
  obtain ⟨_,he,hk⟩:=(hf.and_eventually (h.cf.eventually_const_lt he)).exists;exact hk.not_ge he
end Sheet
end Chambers.Sct.Inlet
