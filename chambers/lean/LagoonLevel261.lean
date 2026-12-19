import LagoonRail261
import HoldLevel261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
variable {X:Bar} {a j d:ℝ}
theorem early (ha:1<a) (hj:0<j) (hd:0<d) (hr:0≤length a j d) (he:(tag a j d).first=0):
    ∀ᶠ Q in 𝓝 (tag a j d),Cut.shelter Q:=by
  let P:=tag a j d
  have hv:0<a:=zero_lt_one.trans ha
  have hu:a≤3:=by
    by_contra! h
    have h₁:a*j*(3-a)*(1+j^2)<0:=mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h)) (by positivity)
    have h₂:0≤a*(1+3*j^2)*length a j d:=by positivity
    rw [sign_tag] at he
    linarith only [he,h₁,h₂]
  have hb:0<1+P.b:=by change 0<1+a*j^2;positivity
  have hq:Hold.sprout P<0:=by
    change d-2*a*j<0
    unfold length at hr
    linarith only [hr,mul_pos (sub_pos.mpr ha) hj]
  have hm:0<3+P.d/Hold.sprout P:=by
    have hc:P.d/Hold.sprout P= -Glide.K P/(1+P.b):=by
      rw [div_eq_div_iff hq.ne hb.ne'];linarith only [Hold.blossom (P:=P) he]
    rw [hc,_root_.neg_div,←sub_eq_add_neg,sub_pos,div_lt_iff₀ hb]
    change a+2*(a*j^2)-1 <3*(1+a*j^2)
    linarith only [hu,mul_nonneg hv.le (sq_nonneg j)]
  have hl:j<Rich.X P:=by
    change j<(a+2*(a*j^2)-1)/d
    rw [lt_div_iff₀ hd]
    unfold length at hr
    linarith only [mul_nonneg hr hj.le,mul_pos (sub_pos.mpr ha) (show 0<1+j^2 by positivity)]
  have ht:0<Hold.meter P:=by
    change 0<a*(Rich.X P)^2-(2*a*j)*Rich.X P+a*j^2
    linarith only [mul_pos hv (sq_pos_of_ne_zero (sub_pos.mpr hl).ne')]
  have hh:=Hold.sign_second (P:=P) hd he hq.ne hm ht
  have hz:Hopf.first (Hold.model P) 0=0:=by rw [Hold.model_mark,show P.first=0 from he,neg_zero]
  have hs:Wheel.Rotor (Hold.model P):=by rw [Hold.model_S];exact SecWeak.rotor ..
  have h₀:tr (Hold.model P) 0=0:=by rw [Hold.model_S];exact (SecWeak.origin ..).2.1
  have h₁:0<det (Hold.model P) 0:=by unfold Hold.model;rw [←P.op_eq];exact (Rich.seen P.op).det
  have hstep:=Hopf.quintic hs.base h₀ h₁ hz (show 0<Hopf.second (Hold.model P) 0*(-1) by linarith only [hh])
  filter_upwards [(Hold.cmodel.tendsto P).eventually (hs.early hstep)] with Q hQ _ _
  exact (hQ (by rw [Hold.model_S];exact (SecWeak.rotor ..).base)).pressed
def mild (X:Bar):=X.Clearance ∧ X.Lip ∧ 0<X.base.first
theorem mild.grow (h:X.mild):∃ᶠ Y in 𝓝 X,Y.Valid ∧ 0<Y.base.first:=
  (h.2.1.dense.and_eventually (h.1.near.and ((X.first_cont h.1.r.ne').eventually_const_lt h.2.2))).mono fun _ hh=>
    ⟨⟨hh.2.1,hh.1⟩,hh.2.2⟩
theorem edge.melt (h:X.edge f) (hc:X.Clearance) (hp:∀ᶠ Q in 𝓝 X.base,Cut.shelter Q)
    (hm:∃ᶠ Y in 𝓝 X,Y.mild):Sheet.HighHeat f ∨ Sheet.LowHeat f:=by
  let L:=fun Z:(Bar×Bar)×ℝ=>(1-Z.2) • Z.1.1+Z.2 • Z.1.2
  have hl:Continuous L:=by unfold L;fun_prop
  have hu:∀ᶠ w:Bar×Bar in 𝓝 (X,X),∀t∈Icc (0:ℝ) 1,(L (w,t)).Clearance ∧ Cut.shelter (L (w,t)).base:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hv:=hl.tendsto ((X,X),t)
    rw [show L ((X,X),t)=X by unfold L;dsimp;module] at hv
    exact hv.eventually (hc.near.and ((X.cbase hc.r.ne').tendsto.eventually hp))
  obtain ⟨S,hS,T,hT,hsub⟩:=mem_nhds_prod_iff.mp hu
  obtain ⟨Y,hy,h₁⟩:=(h.and_eventually hS).exists
  obtain ⟨V,hv,h₂⟩:=(hm.and_eventually (eventually_eventually_nhds.mpr hT)).exists
  obtain ⟨Z,⟨hz,hs⟩,h₃⟩:=(hv.grow.and_eventually h₂).exists
  let F:=fun t:ℝ=>L ((Y,Z),t)
  have he:F 0=Y:=by simp [F,L]
  have hk:F 1=Z:=by simp [F,L]
  have hf:Z.sheet.bears f:=by
    rw [←hk]
    apply travel (F:=F) (hl.comp (continuous_const.prodMk continuous_id)) (he.symm ▸ hy.2.2.2)
    intro t ht
    obtain ⟨hr,hp⟩:=hsub (show (Y,Z)∈S×ˢT from ⟨h₁,h₃⟩) _ ht
    have hh:(F t).Valid:=⟨hr,hy.1.2.lerp hz.2 ht⟩
    exact ⟨hh,hh.site.secure (hh.field ▸ hp)⟩
  apply hf.hot hz.site.pos hz.site.good
  rw [hz.field] at hs
  exact le_of_not_gt fun he=>hs.not_ge (hz.site.sign.mpr he).le
theorem Span.zero (ha:1<a) (hj:0<j):Span a j 0:=by
  refine ⟨ha,hj,le_rfl,by simp,?_,by simp⟩
  simpa [deck] using one_div_lt_one_div_of_lt zero_lt_one ha
theorem dry :length a j (drift a j 0)=0:=by simp [drift,tilt,length];ring
theorem Span.springs (h:Span a j s) (he:(rail a j s).base.first=0):∃ᶠ Y in 𝓝 (rail a j s),Y.mild:=by
  have h₁:=h.pos;have h₂:=h.j
  rw [h.form,sign_tag] at he
  rcases h.s.eq_or_lt with rfl|hp
  · rw [dry,mul_zero,sub_zero] at he
    have hm:3-a=0:=(mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))).resolve_left (by positivity)
    have hu:ContinuousAt (fun t=>rail t j 0) a:=by simp [rail,deck,tilt];fun_prop (disch:=positivity)
    have hv:∀ᶠ t in 𝓝[<] a,(rail t j 0).mild:=by
      filter_upwards [Ioo_mem_nhdsLT h.a] with t ht
      have hh:=Span.zero ht.1 h.j
      refine ⟨hh.clear,⟨le_rfl,le_rfl⟩,?_⟩
      rw [hh.form,sign_tag,dry,mul_zero,sub_zero]
      have h₃:=hh.pos;have h₄:0<3-t:=by linarith only [hm,ht.2]
      positivity
    exact (hu.tendsto.mono_left nhdsWithin_le_nhds).frequently hv.frequently
  have hv:∀ᶠ t in 𝓝[<] s,(rail a j t).mild:=by
    filter_upwards [Ioo_mem_nhdsLT hp] with t ht
    have hh:=h.sub (Ioo_subset_Icc_self ht)
    refine ⟨hh.clear,⟨ht.1.le,le_rfl⟩,?_⟩
    rw [hh.form,sign_tag]
    have hd:=h.lowering (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hp.le) ht.2
    unfold length at he ⊢
    linarith only [he,mul_lt_mul_of_pos_left hd (show 0<a*(1+3*j^2) by positivity)]
  exact (h.smooth.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).frequently hv.frequently
theorem Span.heat (h:Span a j s) (he:(rail a j s).base.first=0) (hd:0<drift a j s) (hk:(rail a j s).edge f):
    Sheet.HighHeat f ∨ Sheet.LowHeat f:=by
  apply hk.melt h.clear _ (h.springs he)
  rw [h.form] at he ⊢
  apply early h.a h.j hd _ he
  rcases h.s.eq_or_lt with rfl|hp
  · exact dry.ge
  exact (h.range hp).le
end Lagoon.Bar
end Chambers.Sct.Inlet
