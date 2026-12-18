import SecMatrix261
import SecCarry261

/-! Every occupied counterclockwise source in the
one-direction, one-saddle locus admits the rotation
parameterization in a direct secant frame. -/
open Set
noncomputable section
namespace Chambers.SecPair
open Node Node.Elliptic Wheel Chambers.Affine
variable {f g : Coeff} {a b c t : ℝ} {A N : Matrix2}

theorem turn_back (hh : Source f 0) (hr : Rotor f) (hf : Focus (jac f 0))
    (h₁ : LeadingRegular f) (hl : leadingTag f=0) (hd : b^2<4*a) (hp : Factored f a b) :
    ∃ t>0,Weak (leftPair f (M a b t)) := by
  have he : 0<(jac f 0).1.2 := by simpa [initial,act,wedge] using hr.rot (1,0) (by simp)
  have hg := pos_of_mul_pos_right (rate_sign hd hf) he.le
  let t := tr f 0 / (-rate a b (jac f 0))
  have ht : 0<t := div_pos hh.2.2.1 hg
  have hl' : t*(-rate a b (jac f 0))=tr f 0 := div_mul_cancel₀ _ hg.ne'
  let g := leftPair f (M a b t)
  have hv := detM_pos hd t
  have hz : tr g 0=0 := by rw [←trace_jac,show g=leftPair f (M a b t) from rfl,jac_left,Node.Elliptic.slope,trace_jac];linarith
  have hs : Sole g := by
    refine ⟨by unfold g;rw [SaddleForm.vel_left,hh.1,act_zero],?_,?_⟩
    · unfold g;rw [SaddleForm.det_left];exact mul_pos hv hh.2.1
    intro p hp hn
    change p∈zeros (leftPair f (M a b t)) at hp
    rw [left_zeros hv.ne'] at hp
    unfold g;rw [SaddleForm.det_left];exact mul_neg_of_pos_of_neg hv (hh.2.2.2 p hp hn)
  have hm : Focus (jac g 0) := by rw [Focus,trace_jac,determinant_jac,hz];linarith only [hs.2.1]
  have hrate : rate a b (jac g 0)<0 := by
    unfold g
    rw [jac_left,flow,trace_jac]
    linarith only [hg,mul_pos ht (mul_pos (D_pos hd) hh.2.2.1)]
  have hd' := pos_of_mul_pos_left (rate_sign hd hm) (neg_pos.mpr hrate).le
  have hi := roots hp hd h₁ t
  exact ⟨t,ht,hs,hz,⟨hs.1,fun _ hp => pos_of_mul_pos_right (hm.sign hp) hd'.le⟩,hi.1,(left_tag hv _).trans hl,hi.2⟩

theorem undo (a b t : ℝ) (p : Plane) :
    act (M a b (-t)) (act (M a b t) p)=determinant (M a b t) • p := by
  ext <;> simp [act,M,determinant,wedge] <;> ring

theorem conjug_field {P : Base} {s : ℝ} (he : Pushes A 0 (c • leftPair f (M a b t)) P.W)
    (hB : P.B s=(1-s) • conjug A (M a b (-t))) :
    Pushes A 0 (((1-s)*c*determinant (M a b t)) • f) (P.F s) := by
  have hs (d : ℝ) (M : Matrix2) (p : Plane) : act (d • M) p=d • act M p := by ext <;> simp [act] <;> ring
  have hm (d : ℝ) (f : Coeff) (p : Space) : pairH (d • f) p=d • pairH f p := smul_hom _ _ _ _
  refine ⟨he.nonsingular,fun z => ?_⟩
  rw [Base.F,leftPair_spec,he.action,hm,leftPair_spec,hB,hs,←act_comp,conj_action he.nonsingular,
    act_comp,act_scale,undo,hm]
  simp only [act_scale,smul_smul,mul_assoc]

theorem Base.earlier (P : Base) (_h₁ : 0<t) (h₂ : t<1) (hf : tr (P.F t) 0^2<4*det (P.F t) 0) :
    t<P.stop := by
  have he := P.test t
  have ht : t*P.C<1-t := by nlinarith only [he,hf,h₂]
  exact (lt_div_iff₀ (show 0<1+P.C by linarith only [P.positive])).mpr (by linarith only [ht])

theorem represent (hh : Source f 0) (hr : Rotor f) (hf : Focus (jac f 0))
    (hi : ¬badInfinity f) (hl : leadingTag f=0) (ha : angularTag f=1) :
    ∃ (P : Base) (w : P.Valid) (s c : ℝ) (A : Matrix2), s∈w.path.interval ∧ 0<c ∧
      0<determinant A ∧ Pushes A 0 (c • f) (P.F s) := by
  obtain ⟨a,b,hd,hfac⟩ := has_Q (delta_negative hi ha)
  obtain ⟨t,ht,hw⟩ := turn_back hh hr hf (leading_of_good_infinity hi) hl hd hfac
  obtain ⟨u,v,h,d,c,A,hgap,hc,hA,he⟩ := SecWeak.framed hw
  let N := conjug A (M a b (-t))
  have hen : trace N=2 := by
    rw [(conjugate A N _ hA.ne' (conj_action hA.ne' _)).1]
    unfold trace M;ring
  obtain ⟨P,s,w,hW,hs,hs',hB⟩ := build hgap (fits_push ht (factor hfac t) he) hen (conj_positive hd ht hA)
  rw [←hW] at he
  let k:= (1-s)*c*determinant (M a b t)
  have hk : 0<k := mul_pos (mul_pos (sub_pos.mpr hs') hc) (detM_pos hd t)
  have hg : Pushes A 0 (k • f) (P.F s) := conjug_field he hB
  have hv := hg.eigenvalues 0
  simp only [act_zero,add_zero,smul_tr,smul_det] at hv
  have hu : tr (P.F s) 0^2<4*det (P.F s) 0 := by
    rw [hv.1,hv.2]
    rw [Focus,trace_jac,determinant_jac] at hf
    linarith only [mul_lt_mul_of_pos_left hf (sq_pos_of_pos hk)]
  exact ⟨P,w,s,k,A,⟨hs,P.earlier hs hs' hu⟩,hk,hA,hg⟩

theorem coverage (hf : f∈U) (hh : Source f 0) (hr : Rotor f) (h₂ : (sizes f 0).2=2)
    (hl : leadingTag f=0) (ha : angularTag f=1) : ∃ P : Base,P.Carry f := by
  have ho := occupied_iff.mpr (show (sizes f 0).2≠0 by rw [h₂];norm_num)
  have he : Focus (jac f 0) := by rw [Focus,trace_jac,determinant_jac];exact (occupied_focus ho).2
  obtain ⟨P,w,s,c,A,hs,hc,hA,hg⟩ := represent hh hr he (fun h => no_event hf (.inr (.inl h))) hl ha
  have hj := joined_scale hf hc
  have hk := hj.trans (Affine.joined_change hA 0 hj.target_mem)
  rw [(change_spec A 0 _ hA.ne').unique hg] at hk
  have hh := (sizes_scale hc.ne' f 0).trans (hg.sizes_eq 0)
  rw [act_zero,add_zero] at hh
  have hq : (sizes (w.path.F s) 0).2=2 := (congrArg Prod.snd hh).symm.trans h₂
  exact ⟨P,w,((Route.ok_of_count hs hk.target_mem hq).chosen hk.target_mem).prepend hk⟩

end Chambers.SecPair
