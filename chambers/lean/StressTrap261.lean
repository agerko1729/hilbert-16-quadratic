import StressHorizontal261

/-! Under strict rotation an earlier orbit cannot cross
a later periodic orbit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open Chambers.Affine Wheel Lift
variable {f g : Coeff} {K G : Set Plane} {t : ℝ} {v : Plane} {x : ℝ → Plane}

theorem moving (h : Guard f K) (hd : HasDerivAt x v t)
    (hm : x t ∈ rim K) (hv : 0<wedge (vel f (x t)) v) :
    ∀ᶠ u in 𝓝[<] t, x u ∉ inner K := by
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
  rw [sign_pos (sub_pos.mpr (show u<t from hu))] at he
  exact fun hi => (sub_pos.mp (sign_eq_one_iff.mp he)).not_ge ((B.inside h hh).mp hi).le

def tight (f : Coeff) (p v : Plane) :=
    0<wedge (vel f p) v ∨ (vel f p=0 ∧ ∃r:ℝ,r<0 ∧ v=r • p)

theorem tight.raise {p : Plane} {a : ℝ} (h : tight f p v) (ha : 0<a) : tight f p (a • v) := by
  rcases h with hv|⟨hh,r,hr,rfl⟩
  · left;rw [wedge_scale₂];exact mul_pos ha hv
  exact .inr ⟨hh,a*r,mul_neg_of_pos_of_neg ha hr,smul_smul ..⟩

theorem earlier (h : Guard f K) (hd : HasDerivAt x v t) (hm : x t ∈ rim K) (hv : tight f (x t) v) :
    ∀ᶠ u in 𝓝[<] t, x u ∉ inner K := by
  rcases hv with hr|⟨he,r,hr,he'⟩
  · exact moving h hd hm hr
  have hz : spin f (x t)=0 := by simp [spin,he,wedge]
  have h₁ : Differentiable ℝ (spin f) := by unfold spin vel hom wedge;fun_prop
  have h₂ := (h₁ (x t)).hasFDerivAt.comp_hasDerivAt t hd
  rw [he',h.toRotor.spin_turn _ _ hz] at h₂
  have hp : 0<deriv (spin f ∘ x) t := by
    rw [h₂.deriv];exact neg_pos.mpr (mul_neg_of_neg_of_pos hr (h.rot _ (h.nonzero hm.1)))
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos hp hz
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hu'
  have he := sign_eq_neg_one_iff.mp (hu.trans (sign_neg (sub_neg.mpr hu')))
  exact fun hi=>he.not_ge (h.closed_spin (subset_closure hi))

theorem stays {a b : ℝ} (h : Guard f K) (hc : Continuous x) (ha : x a∈inner K) (hab : a≤b)
    (hw : ∀ t,x t∈rim K → ∃v,HasDerivAt x v t ∧ tight f (x t) v) : x b∈inner K := by
  by_contra hn
  let T := Icc a b ∩ x ⁻¹' (inner K)ᶜ
  have hT : IsCompact T := isCompact_Icc.inter_right ((inner_open h.finiteSize.isClosed).isClosed_compl.preimage hc)
  obtain ⟨r,⟨hr,hr'⟩,hmin⟩ := hT.exists_isLeast ⟨b,⟨hab,le_rfl⟩,hn⟩
  have har := hr.1.lt_of_ne (fun e=>hr' (e ▸ ha))
  have hp : ∀ᶠt in 𝓝[<] r,x t∈inner K := by
    filter_upwards [Ioo_mem_nhdsLT har] with t ht
    by_contra he
    exact ht.2.not_ge (hmin ⟨⟨ht.1.le,ht.2.le.trans hr.2⟩,he⟩)
  have he := isClosed_closure.mem_of_tendsto ((hc.tendsto r).mono_left nhdsWithin_le_nhds)
    (hp.mono fun _ ht => subset_closure ht)
  have hs := (h.closure_cases he).resolve_left hr'
  obtain ⟨v,hd,hv⟩ := hw _ hs
  exact (hp.and (earlier h hd hs hv)).exists.elim fun _ he=>he.2 he.1

theorem trap (h : Guard f K) (hg : Rotor g) (hfin : (zeros g).Finite) (hd : 0<det g 0) (hp : 0<tr g 0)
    {φ : Plane→Plane} (hc : Continuous φ) (hb : φ 0=0) (hs : IsCompact (φ ⁻¹' closure (inner K)))
    (hi : ∀p,φ p∈rim K → ∃ M : Plane →L[ℝ] Plane,HasFDerivAt φ M p ∧ tight f (φ p) (M (vel g p)))
    (hv : ∀p,φ p∈closure (inner K) → p≠0 → spin g p≤0 → p.1≠0 ∧ (vel g p).1≠0) :
    ∃G,(field g).PeriodicOrbit G ∧ G⊆φ ⁻¹' closure (inner K) := by
  have hh : ∀ᶠp in 𝓝[≠] (0:Plane),φ p∈inner K :=
    (hc.continuousAt.eventually_mem ((inner_open h.finiteSize.isClosed).mem_nhds (hb.symm ▸ h.origin))).filter_mono nhdsWithin_le_nhds
  obtain ⟨p,hp',hne⟩ := (hh.and eventually_mem_nhdsWithin).exists
  obtain ⟨z,hz,hz'⟩ := Solution.complete g (up_disk p)
  have hw : 0<(z 0).2 := by rw [hz];exact up_pos _
  have he : affine (z 0)=p := by rw [hz,affine_up]
  have hm : compact g (z 0)≠0 := by
    intro ht
    have he' := (finite_zero hw.ne' ht).2
    rw [he] at he'
    exact (hv _ (subset_closure hp') hne (by simp [spin,he',wedge])).2 (by rw [he'];rfl)
  have ht := hz'.trajectory hm
  have hj (t : ℝ) := ht.affine_rate (ht.height_pos hw t).ne'
  have hcont : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t=>(hj t).continuousAt
  refine compact_forces hg hfin hd hp hs hv ht hw ?_
  filter_upwards [eventually_ge_atTop 0] with t ht'
  apply subset_closure
  exact stays h (hc.comp hcont) (by simpa [he] using hp') ht' (by
    intro u hu
    obtain ⟨M,hM,he'⟩ := hi _ hu
    exact ⟨_,hM.comp_hasDerivAt u (hj u), by rw [map_smul];exact he'.raise (ht.height_pos hw u)⟩)

end Chambers.Fence.Crowd.Stress
