import LagoonBreeze261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
variable {X Y J:Bar} {E:Base}
def Lip (X:Bar):Prop:=0≤X.n ∧ X.n≤X.m
theorem Lip.dense (h:X.Lip):∃ᶠ Y in 𝓝 X,Y.gap:=by
  let L:=fun t:ℝ=>((X.r,X.z),(X.m+2*t,X.n+t))
  have hl:Continuous L:=by unfold L;fun_prop
  have he:L 0=X:=by simp [L,r,z,m,n]
  have hh:∀ᶠ t in 𝓝[>] (0:ℝ),gap (L t):=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp:0<t:=ht
    change 0<X.n+t ∧ X.n+t<X.m+2*t
    constructor <;> linarith only [h.1,h.2,hp]
  exact ((he ▸ hl.tendsto 0).mono_left nhdsWithin_le_nhds).frequently hh.frequently
theorem gap.lerp (h:X.gap) (k:Y.gap) (ht:t∈Icc (0:ℝ) 1):((1-t) • X + t • Y).gap:=by
  have key:∀a b:ℝ,0<a → 0<b → 0<(1-t)*a+t*b:=by
    intro a b ha hb
    rcases ht.1.eq_or_lt with he|hp
    · rwa [←he,zero_mul,sub_zero,one_mul,add_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos hp hb)
  change 0<(1-t)*X.n+t*Y.n ∧ (1-t)*X.n+t*Y.n<(1-t)*X.m+t*Y.m
  exact ⟨key _ _ h.1 k.1,by linarith only [key _ _ (sub_pos.mpr h.2) (sub_pos.mpr k.2)]⟩
theorem travel {F:ℝ→Bar} (hc:Continuous F) (hf:(F 0).sheet.bears f)
    (h:∀s∈Icc (0:ℝ) 1,(F s).Valid ∧ (F s).sheet.ashore):(F 1).sheet.bears f:=by
  have hl:ContinuousOn (sheet ∘ F) (Icc 0 1):=fun s hs=>((h s hs).1.cs.comp hc.continuousAt).continuousWithinAt
  exact hf.travel (isPreconnected_Icc.image _ hl)
    (by rintro _ ⟨s,hs,rfl⟩;exact (h s hs).2)
    (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)) (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))
theorem connect (hp:Pressure X.base (fderiv ℝ base X J)) (h:X.Clearance) (hf:X.base.first<0) (ho:(field f).cycles.encard=1):
    ∀ᶠ w:Step in 𝓝 (X,J,0),w.1.state f → 0<w.2.2 →(w.1+w.2.2 • w.2.1).gap →(w.1+w.2.2 • w.2.1).state f:=by
  let P:=fun w:Step×ℝ=>(w.1.1,w.1.2.1,w.2*w.1.2.2)
  have cp:Continuous P:=by unfold P;fun_prop
  have hm:∀ᶠ w:Step in 𝓝 (X,J,0),∀s∈Icc (0:ℝ) 1,w.1.state f → 0≤s*w.2.2 →
      (w.1+(s*w.2.2) • w.2.1).gap → (w.1+(s*w.2.2) • w.2.1).sheltered:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht:P ((X,J,0),t)=(X,J,0):=by simp [P]
    have hu:=cp.tendsto ((X,J,0),t)
    rw [ht] at hu
    exact hu.eventually (advance hp h hf ho)
  filter_upwards [hm] with w hw hy ht hg
  let F:=fun s:ℝ=>w.1+(s*w.2.2) • w.2.1
  have hs:∀s∈Icc (0:ℝ) 1,(F s).sheltered:=by
    intro s hh
    apply hw s hh hy (mul_nonneg hh.1 ht.le)
    convert hy.1.2.lerp hg hh using 1;module
  have hz:F 0=w.1:=by simp [F]
  have hu:F 1=w.1+w.2.2 • w.2.1:=by simp [F]
  have hc:Continuous F:=by unfold F;fun_prop
  rw [←hu]
  obtain ⟨hr,ha,hh⟩:=hs _ (right_mem_Icc.mpr zero_le_one)
  exact ⟨hr,ha,hh,travel hc (hz.symm ▸ hy.2.2.2) fun s hh=>⟨(hs s hh).1,(hs s hh).2.2⟩⟩
theorem depart (hp:Pressure X.base (fderiv ℝ base X J)) (h:X.Clearance) (hf:X.base.first<0)
    (ho:(field f).cycles.encard=1) (hw:X.edge f):
    ∀ᶠ w:Bar×ℝ in 𝓝 (J,0),0<w.2 → (X+w.2 • w.1).Lip → (X+w.2 • w.1).edge f:=by
  obtain ⟨T,hT,hopen,ht₀⟩:=mem_nhds_iff.mp (connect hp h hf ho)
  have hc:Continuous (fun w:Bar×ℝ=>(X,w)):=continuous_const.prodMk continuous_id
  filter_upwards [(hc.tendsto (J,0)).eventually (hopen.eventually_mem ht₀)] with w he ht hl
  let F:=fun Z:Bar=>fun Y:Bar=>(Y,w.2⁻¹ • (Z-Y),w.2)
  have hb:Continuous (fun Z=>F Z X):=by unfold F;fun_prop
  have h₀:F (X+w.2 • w.1) X=(X,w):=by simp [F,ht.ne']
  refine (hl.dense.and_eventually ((hb.tendsto _).eventually (hopen.eventually_mem (h₀.symm ▸ he)))).mono ?_
  rintro Z ⟨hg,hh⟩
  have hu:Continuous (F Z):=by unfold F;fun_prop
  obtain ⟨Y,hy,hk⟩:=(hw.and_eventually ((hu.tendsto X).eventually (hopen.eventually_mem hh))).exists
  have ha:=hT hk hy ht
  simp only [F,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,add_sub_cancel] at ha
  exact ha hg
theorem arc (hp:Pressure X.base E) (h:X.Clearance) (hf:X.base.first<0)
    (ho:(field f).cycles.encard=1) (hw:X.edge f)
    {L:ℝ→Bar} (hz:L 0=X) (hl:DifferentiableAt ℝ L 0) (he:HasDerivAt (base ∘ L) E 0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),(L t).Lip → (L t).edge f:=by
  subst X
  have hd:=hl.hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add] at hd
  have hu:=(((smbase h.r.ne').differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hl.hasDerivAt).unique he
  rw [←hu] at hp
  filter_upwards [(hd.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually (depart hp h hf ho hw),self_mem_nhdsWithin] with t hh ht
  have hi:0<t:=ht
  simpa [hi.ne'] using hh ht
theorem edge.nonpos (h:X.edge f) (hc:X.Clearance):X.base.first≤0:=by
  by_contra! he
  obtain ⟨_,hy,hh⟩:=(h.and_eventually ((X.first_cont hc.r.ne').eventually_const_lt he)).exists
  exact hh.not_ge hy.2.1.le
end Lagoon.Bar
end Chambers.Sct.Inlet
