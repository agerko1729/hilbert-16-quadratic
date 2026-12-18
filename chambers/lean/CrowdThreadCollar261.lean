import CrowdThread261
/-! An open collar at small scale joins the weak
attractors to the real-slope-zero alignment. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Bench
open SecPair.Base
variable {P : SecPair.Base} {s t : ℝ} {f : Coeff}

def shrink (P : SecPair.Base) (s : ℝ) := make ((1-s)*P.x-s) P.u ((1-s)*P.r) P.a
theorem shrink_a (P : SecPair.Base) (s : ℝ) : (shrink P s).a=P.a := make_a ..
theorem shrink_u (P : SecPair.Base) (s : ℝ) : (shrink P s).u=P.u := rfl
theorem shrink_d (P : SecPair.Base) (s : ℝ) : (shrink P s).d=(1-s)*P.d-s := by unfold d shrink make x r;ring
theorem shrink_start (P : SecPair.Base) : shrink P 0=P := by simp [shrink,make_self]
theorem shrink_floor (P : SecPair.Base) (s : ℝ) : floorSign (shrink P s)=(1-s)*floorSign P-s := by
  unfold floorSign;rw [shrink_d,shrink_u];change _-((1-s)*P.r)*P.u^2=_;ring
def strong (P : SecPair.Base) := 4*P.a*(P.v+bias P)-(P.r*P.u)^2
theorem strong_light (ha : 0<P.a) (hs : 0<strong P) : Lit P := by
  intro z hz
  unfold strong at hs
  unfold cone at hz
  unfold lamp
  apply pos_of_mul_pos_right _ ha.le
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha.le hz,hs,sq_nonneg (2*P.a*z+P.r*P.u)]
theorem side_neg {a : ℝ} (ha : a<0) (ht : t∈Icc (0:ℝ) 1) : (1-t)*a-t<0 := by
  rcases ht.1.eq_or_lt with he|he
  · simpa only [←he,sub_zero,one_mul] using ha
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) ha.le]

theorem collar (h : Thread P) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀s∈Icc (0:ℝ) 1,Thread (pack (shrink P s) t) := by
  let F:=fun z:ℝ×ℝ=>pack (shrink P z.2) z.1
  have hc : Continuous F := by unfold F pack shrink make W₀ a x r u v SecWeak.A;fun_prop
  have h₁ : Continuous (fun z=>4*P.u-(F z).x^2) := by unfold x;fun_prop
  have h₂ : Continuous (fun z=> (F z).a) := by unfold a SecWeak.A x r u v;fun_prop
  have h₃ : Continuous (fun z=>landing (F z)) := by unfold landing a SecWeak.A x r u v;fun_prop
  have h₄ : Continuous (fun z=>strong (F z)) := by unfold strong bias a SecWeak.A x r u v;fun_prop
  have h₅ : Continuous (fun z:ℝ×ℝ=>signAt (shrink P z.2) z.1) := by
    unfold signAt floorSign d first SecWeak.E shrink make x r u v;fun_prop
  have hw : ∀ᶠ t in 𝓝 (0:ℝ),∀s∈Icc (0:ℝ) 1,
      0<4*P.u-(F (t,s)).x^2 ∧ 0<(F (t,s)).a ∧ 0<landing (F (t,s)) ∧
      0<strong (F (t,s)) ∧ signAt (shrink P s) t<0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hi : 0<1-P.u := sub_pos.mpr h.toLobe.thin
    have hv := h.toLobe.up
    have ha : 0<4*P.u-(F (0,s)).x^2 := by simp [F,pack_x,hv]
    have hb : 0<(F (0,s)).a := by simpa [F,pack_a,shrink_u] using hi
    have hd : 0<landing (F (0,s)) := by simpa [F,pack_landing,shrink_u] using hi
    have hj : 0<strong (F (0,s)) := by
      simp [strong,bias,F,pack_a,pack_r,pack_v,pack_u,shrink_u]
      positivity
    have hk : signAt (shrink P s) 0<0 := by
      simpa [signAt,shrink_floor] using side_neg (floor_neg h.toLobe h.slant h.post h.mark) hs
    exact (h₁.continuousAt.eventually_const_lt ha).and ((h₂.continuousAt.eventually_const_lt hb).and
      ((h₃.continuousAt.eventually_const_lt hd).and ((h₄.continuousAt.eventually_const_lt hj).and
        (h₅.continuousAt.eventually_lt_const hk))))
  filter_upwards [hw.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht ht' s hs
  change 0<t at ht'
  obtain ⟨ha,hb,hc,hd,he⟩ := ht s hs
  refine ⟨⟨sub_pos.mp ha,hb,?_⟩,?_,?_,hc,?_,strong_light hb hd⟩
  · rw [pack_a,pack_u]
    have hh : 0<W₀ (shrink P s) := by unfold W₀;rw [shrink_a,shrink_u];exact h.toLobe.wp
    exact sub_lt_self _ (mul_pos (sq_pos_of_pos ht') hh)
  · rw [pack_r]
    exact mul_nonpos_of_nonneg_of_nonpos ht'.le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) h.slant)
  · rw [pack_d,shrink_d];exact mul_neg_of_pos_of_neg ht' (side_neg h.post hs)
  rw [pack_first];exact mul_neg_of_pos_of_neg ht' he

theorem go {X : Type*} [TopologicalSpace X] {A : Set X} {Z : X→SecPair.Base}
    {x y : X} (hA : IsPreconnected A) (hc : ContinuousOn Z A)
    (hh : ∀t∈A,Hopf.available (Z t).W) (hx : x∈A) (hy : y∈A)
    (h : Hopf.approaches f (Z x).W) : Hopf.approaches f (Z y).W := by
  apply h.wall (hA.image (W ∘ Z) (contW.comp_continuousOn hc)) _ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨(SecWeak.origin ..).1,(SecWeak.origin ..).2.1,hh u hu⟩

theorem Thread.cross (h : Thread P) (hf : Hopf.approaches f P.W) :
    ∃ Q : SecPair.Base,Thread Q ∧ Q.r=0 ∧ Hopf.approaches f Q.W := by
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,hm⟩ := (hb.and (collar h)).exists
  have hc : Continuous (pack P) := by unfold pack make;fun_prop
  have he : Hopf.approaches f (pack P t).W := go isPreconnected_Ioc hc.continuousOn
    (fun _ h' => (h.narrow h').available) ⟨zero_lt_one,le_rfl⟩ ⟨ht.1,ht.2.le⟩ (by rwa [pack_one])
  let F:=fun s=> pack (shrink P s) t
  have hj : Continuous F := by unfold F pack shrink make W₀ a x r u v SecWeak.A;fun_prop
  refine ⟨F 1,hm _ ⟨zero_le_one,le_rfl⟩,?_,?_⟩
  · rw [show (F 1).r=t*((1-1)*P.r) from rfl];ring
  apply go isPreconnected_Icc hj.continuousOn (fun _ ht=>(hm _ ht).available)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rwa [show F 0=pack P t by unfold F;rw [shrink_start]]
end Chambers.Fence.Crowd.Bench
