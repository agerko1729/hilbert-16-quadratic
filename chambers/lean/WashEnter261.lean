import StressTrap261
import WheelRobust261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Wheel.Wash
open Chambers.Affine
variable {f g:Coeff} {K:Set Plane} {x:ℝ→Plane} {v p:Plane} {t a b:ℝ}
theorem enter (h : Guard f K) (hd : HasDerivAt x v t)
    (hm : x t ∈ rim K) (hv : 0<wedge (vel f (x t)) v) :
    ∀ᶠ u in 𝓝[>] t, x u ∈ inner K := by
  let B : Face := ⟨x t,h.nonzero hm.1⟩
  have hs : 0<spin f B.e := (h.moving hm).resolve_right (by intro he;simp [he,wedge] at hv)
  have hx : B.X (x t)=1 := B.x_mid
  have hy : B.Y (x t)=0 := by
    change (act B.N B.e).2=0
    rw [←B.mid,B.point_frame];simp
  have hu : B.u (x t)=0 := B.u_mid
  have ha : 0<B.angular f 1 0 := B.positive h.toRotor _ _ (by rw [B.mid];exact hs)
  have hd₁ : HasDerivAt (B.X ∘ x) (B.X v) t := (B.act_d hd).fst
  have hd₂ : HasDerivAt (B.Y ∘ x) (B.Y v) t := (B.act_d hd).snd
  have hd₃ : HasDerivAt (B.u ∘ x) (B.Y v) t := by
    apply (hd₂.div hd₁ (by simp [hx])).congr_deriv
    simp [hx,hy]
  have hrad : HasDerivAt (B.radius h) (B.growth f 1 0/B.angular f 1 0) ((B.u ∘ x) t) := by
    rw [comp_apply,hu]
    have he : 0<spin f (B.boundary h 0) := by rw [Face.boundary,B.starts h hm,B.mid];exact hs
    simpa [Face.slopeAt,B.starts h hm] using B.rim_d h he
  let gap := fun t => B.X (x t)-B.radius h (B.u (x t))
  have hg : gap t=0 := by simp [gap,hx,hu,B.starts h hm]
  have hneg : deriv gap t<0 := by
    have he : HasDerivAt gap (B.X v-B.growth f 1 0/B.angular f 1 0*B.Y v) t := hd₁.sub (hrad.comp t hd₃)
    rw [he.deriv,sub_neg,div_mul_eq_mul_div,lt_div_iff₀ ha]
    have hp := mul_pos B.posN hv
    change 0<determinant B.N*wedge (vel f B.e) v at hp
    rw [←act_wedge,B.mid_velocity h.toRotor] at hp
    unfold Face.X Face.Y wedge at *
    linarith only [hp]
  have he := eventually_nhdsWithin_sign_eq_of_deriv_neg hneg hg
  have hh := hd₁.continuousAt.eventually_const_lt (show 0<(B.X ∘ x) t by simp [hx])
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hh.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u he hh hu
  rw [sign_neg (sub_neg.mpr (show t<u from hu))] at he
  exact (B.inside h hh).mpr (sub_neg.mp (sign_eq_neg_one_iff.mp he))


theorem stays (h:Guard f K) (hs:Enters g f K) (hz:(field g).ArcODE x a b)
    (ha:x a∈inner K) (hab:a≤b):x b∈inner K:=by
  by_contra hn
  let T:= Icc a b ∩ x ⁻¹' (inner K)ᶜ
  have hc:ContinuousOn x (Icc a b):= fun t ht=>(hz t ht).continuousAt.continuousWithinAt
  have hT:IsCompact T:=isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (inner_open h.finiteSize.isClosed).isClosed_compl) inter_subset_left
  obtain ⟨r,⟨hr,hr'⟩,hm⟩:=hT.exists_isLeast ⟨b,⟨hab,le_rfl⟩,hn⟩
  have hp:=hr.1.lt_of_ne (fun he=>hr' (he ▸ ha))
  have hu:∀ᶠ u in 𝓝[<] r,x u∈inner K:=by
    filter_upwards [Ioo_mem_nhdsLT hp] with u hu
    by_contra! hh
    exact hu.2.not_ge (hm ⟨⟨hu.1.le,hu.2.le.trans hr.2⟩,hh⟩)
  have hd:=hz r hr
  rw [field_eval] at hd
  have hv:=isClosed_closure.mem_of_tendsto (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hu.mono fun _ h=>subset_closure h)
  have hw:=(h.closure_cases hv).resolve_left hr'
  exact (hu.and (Fence.Crowd.Stress.moving h hd hw (hs _ hw))).exists.elim fun _ hx=>hx.2 hx.1
theorem entered (h:Guard f K) (hs:Enters g f K) (hz:(field g).ArcODE x a b)
    (ha:x a∈closure (inner K)) (hab:a<b):x b∈inner K:=by
  rcases h.closure_cases ha with ha|ha
  · exact stays h hs hz ha hab.le
  have hd:=hz a ⟨le_rfl,hab.le⟩
  rw [field_eval] at hd
  obtain ⟨c,hc,hd⟩:=((enter h hd ha (hs _ ha)).and (Ioo_mem_nhdsGT hab)).exists
  exact stays h hs (fun t ht=>hz t ⟨hd.1.le.trans ht.1,ht.2⟩) hc hd.2.le
theorem trapped (h:Guard f K) (hs:Enters g f K):(field g).Traps (closure (inner K)):=by
  intro z a b hz ha t ht
  rcases ht.1.eq_or_lt with rfl|hh
  · exact ha
  exact subset_closure (entered h hs (fun u hu=>hz u ⟨hu.1,hu.2.trans ht.2⟩) ha hh)
end Chambers.Wheel.Wash