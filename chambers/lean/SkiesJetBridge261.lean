import SkiesJetAir261
import SkiesMiddleDry261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel
variable {f g:Coeff} {K:Set Plane} {M:Matrix2} {c:ℝ}
theorem scaled_speed (f:Coeff) (r:ℝ) (x:Plane) : vel (r • f) x=r • vel f x:=smul_hom ..
theorem zoom (h:Guard g K) (hm:Pushes M 0 g (c • f)) (hp:0<determinant M) (hc:0<c) (hr:Rotor f):
    Guard f (act M '' K):=by
  have ht (x:Plane):c • vel f (act M x)=act M (vel g x):=by simpa [scaled_speed] using hm.forward x
  have ha:Continuous (act M):=by unfold act;fun_prop
  refine ⟨hr,h.finiteSize.image ha,?_,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    have he':x=0:=by rw [←inv_act M x hp.ne',he,act_zero]
    exact h.outside (he' ▸ hx)
  · rintro _ ⟨x,hx,rfl⟩ he
    have hn:vel g x≠0:=by
      intro hz;have hi:=ht x;rw [hz,act_zero] at hi
      exact he ((smul_eq_zero.mp hi).resolve_left hc.ne')
    obtain ⟨y,hy,hw,h₀,hd⟩:=h.through x hx hn
    obtain ⟨z,u,hz,hu,hq,hh⟩:=motion_place hm hy hw
    have hg:Trajectory f (fun t=>z (c⁻¹*t)):=by
      have:=hz.clock (inv_ne_zero hc.ne') (fun t=>by simpa using (hasDerivAt_id' t).const_mul c⁻¹)
      simpa [smul_smul,hc.ne',Function.comp_def] using this
    refine ⟨_,hg,by simpa using hq,?_,?_⟩
    · simpa [hu,h₀,Wheel.place] using hh 0
    intro t
    obtain ⟨s,hs⟩:=u.surjective (c⁻¹*t)
    exact ⟨_,hd s,by simpa [hs,Wheel.place] using (hh s).symm⟩
  intro p hn
  let x:=act (inv M) p
  have he:act M x=p:=act_inv _ _ hp.ne'
  have hx:x≠0:=fun hp=>hn (by rw [←he,hp,act_zero])
  obtain ⟨r,ht',hv,hg⟩:=h.covers x hx
  have hi:act M (r • x)=r • p:=by rw [act_scale,he]
  refine ⟨r,ht',⟨_,hv,hi⟩,?_⟩
  have hu:=ht (r • x)
  rw [hi] at hu
  rcases hg with hg|hg
  · left;apply pos_of_mul_pos_right _ hc.le
    have hr:=act_wedge M (r • x) (vel g (r • x))
    rw [hi,←hu] at hr
    have hw:=mul_pos hp hg
    unfold spin wedge at *
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linarith only [hw,hr]
  right;rw [hg,act_zero] at hu;exact (smul_eq_zero.mp hu).resolve_left hc.ne'

structure Bridge (M:Matrix2) (c:ℝ) (f g:Coeff):Prop where
  direct:0<determinant M
  scale:0<c
  push:Pushes M 0 (c • f) g
theorem Bridge.interior (h:Bridge M c f g) (hg:¬badInfinity g) : ¬badInfinity f :=
  fun he=>hg (h.push.infinity (scale_badInfinity c he))
theorem Bridge.simple (h:Bridge M c f g) (hg:SimpleZeros g):SimpleZeros f:=by
  have hs:=simple_push h.push.inverse hg
  intro p hp he
  apply hs p
  · rw [scaled_speed,hp,smul_zero]
  rw [smul_det,he,mul_zero]
theorem Bridge.guard (h:Bridge M c f g) (hr:Rotor f) (hg:Guard g K):∃L,Guard f L:=by
  have hp:0<determinant (inv M):=by
    apply pos_of_mul_pos_left _ h.direct.le
    rw [←det_comp,inv_comp _ h.direct.ne'];norm_num [Id2,determinant,wedge]
  exact ⟨_,zoom hg (by simpa only [act_zero,neg_zero] using h.push.inverse) hp h.scale hr⟩
theorem Bridge.period (h:Bridge M c f g) (hg:Binest.Circle f 0 K):∃L,Binest.Circle g 0 L:=by
  have he:=(clockChange f c h.scale.ne').periodic hg.orbit
  change (field (c • f)).PeriodicOrbit (id '' K) at he
  rw [image_id] at he
  have hc:Binest.Circle (c • f) 0 K:=⟨he,hg.around,by rw [scaled_speed,hg.zero,smul_zero]⟩
  exact ⟨_,by simpa only [act_zero,zero_add] using hc.push h.push⟩
end Chambers.Skies.Median.Jet