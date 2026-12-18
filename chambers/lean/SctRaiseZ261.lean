import SctLoose261

/-! Increasing the descending angular root at fixed gap
    decreases saddle trace. At a first negative-side
    obstruction the saddle trace is less than 3z. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
variable (P : Base)
def height (x : ℝ) := (x^3+(1+P.b-P.a)*x+P.h)/(1+x^2)
def along (x : ℝ) : Base := (P.slice (P.height x),x)
def openAt (x : ℝ) := (P.along x).w<(P.along x).k

theorem height_eq (x : ℝ) : P.height x*(1+x^2)=x^3+(1+P.b-P.a)*x+P.h := div_mul_cancel₀ _ (by positivity)
theorem zero_at (x : ℝ) : (P.along x).cubic x=0 := by
  change x^3-P.height x*x^2+(1+P.b-P.a)*x+(P.h-P.height x)=0
  linarith only [P.height_eq x]
theorem height_diff (x : ℝ) :
    HasDerivAt P.height (((P.along x).w-(P.along x).k)/(1+x^2)) x := by
  apply (((((hasDerivAt_id' x).pow 3).add ((hasDerivAt_id' x).const_mul _)).add_const _).div
    (((hasDerivAt_id' x).pow 2).const_add _) (by positivity : 1+x^2≠0)).congr_deriv
  simp [w,k,along,slice,a,b,z,d,height];field_simp;ring

theorem cont_height : Continuous P.height := continuous_iff_continuousAt.mpr fun x => (P.height_diff x).continuousAt
theorem cont_along : Continuous P.along := (P.cont_slice.comp P.cont_height).prodMk continuous_id
theorem cont_w : Continuous w := by unfold w d b z;fun_prop
theorem cont_k : Continuous k := by unfold k d a z;fun_prop
theorem isOpen_at : IsOpen {x | P.openAt x} :=
  isOpen_lt (cont_w.comp P.cont_along) (cont_k.comp P.cont_along)

variable {P} {s t : ℝ} {f : Coeff}

theorem Loose.height (h : P.Loose) : P.height P.z=P.d := by
  apply (div_eq_iff (by positivity : 1+P.z^2≠0)).mpr
  have hv:=h.zero;unfold cubic at hv;linarith only [hv]

theorem Loose.along (h : P.Loose) : P.along P.z=P := by rw [Base.along,h.height,P.ends];rfl

theorem descending (hv : ∀ x∈Ioo s t, P.openAt x) : StrictAntiOn P.height (Icc s t) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) P.cont_height.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(P.height_diff x).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (hv x hx)) (by positivity)

theorem Calm.rise (h : P.Calm) (ht : P.z≤t) (he : ∀ x∈Icc P.z t, P.openAt x) (hf : P.Chosen f) :
    (P.along t).Calm ∧ (P.along t).Chosen f ∧ (P.along t).d≤P.d := by
  have hm := (descending (fun x hx => he x (Ioo_subset_Icc_self hx))).antitoneOn
  have hd (x : ℝ) (hx : x∈Icc P.z t) : (P.along x).d≤P.d := by
    exact (hm (left_mem_Icc.mpr ht) hx hx.1).trans_eq h.1.height
  have hs : ∀ Q∈P.along '' (Icc P.z t), Q.Calm := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.down ⟨h.1.gap,P.zero_at _,he x hx⟩ rfl rfl rfl (hd _ hx)
  have h₁ := mem_image_of_mem P.along (left_mem_Icc.mpr ht)
  have h₂ := mem_image_of_mem P.along (right_mem_Icc.mpr ht)
  rw [h.1.along] at h₁
  exact ⟨hs _ h₂,hf.wall (isPreconnected_Icc.image _ P.cont_along.continuousOn) hs h₁ h₂,hd _ (right_mem_Icc.mpr ht)⟩

theorem Calm.pass (h : P.Calm) (hz : P.z≤0) (hd : P.d<0)
    (he : ∀ x∈Icc P.z 0, P.openAt x) (hf : P.Chosen f) : negativeAccess f := by
  obtain ⟨l,r,hr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (P.isOpen_at.mem_nhds (he _ (right_mem_Icc.mpr hz)))
  obtain ⟨t,ht,hu⟩ := exists_between hr.2
  have hk : ∀ x∈Icc P.z t, P.openAt x := by
    intro x hx
    rcases le_total x 0 with h₁|h₁
    · exact he _ ⟨hx.1,h₁⟩
    exact hs ⟨hr.1.trans_le h₁,hx.2.trans_lt hu⟩
  obtain ⟨hv,ha,hb⟩ := h.rise (hz.trans ht.le) hk hf
  exact ⟨P.along t,hv.1.valid ht,hb.trans_lt hd,ha⟩

def blockedAt (P : Base) (t : ℝ) := P.z<t ∧ (P.along t).k=(P.along t).w ∧ ∀ x∈Ico P.z t, P.openAt x

theorem Loose.block (h : P.Loose) {v : ℝ} (he : ¬∀ x∈Icc P.z v, P.openAt x) :
    ∃ t≤v,P.blockedAt t := by
  push Not at he
  obtain ⟨x,hx,he⟩ := he
  let S := Icc P.z v∩{x | P.openAt x}ᶜ
  have hc : IsCompact S := isCompact_Icc.inter_right P.isOpen_at.isClosed_compl
  obtain ⟨s,⟨hs,hsp⟩,hm⟩ := hc.exists_isLeast ⟨x,hx,he⟩
  have ht : P.z<s := hs.1.lt_of_ne (by rintro rfl;apply hsp;change P.openAt P.z;unfold openAt;rw [h.along];exact h.middle)
  have hh (t : ℝ) (ht : t∈Ico P.z s) : P.openAt t := by
    by_contra hn
    exact ht.2.not_ge (hm ⟨⟨ht.1,ht.2.le.trans hs.2⟩,hn⟩)
  refine ⟨s,hs.2,ht,le_antisymm (le_of_not_gt hsp) ?_,hh⟩
  have hs : s∈closure (Ico P.z s) := by rw [closure_Ico ht.ne];exact right_mem_Icc.mpr ht.le
  exact closure_minimal (fun x hx => (hh x hx).le) (isClosed_le (cont_w.comp P.cont_along) (cont_k.comp P.cont_along)) hs

theorem blockedAt.trace (h : P.blockedAt t) (ht : t≤0) : P.height t<3*t := by
  have hm := descending (fun x hx => h.2.2 x (Ioo_subset_Ico_self hx))
  have hs := hm (left_mem_Icc.mpr h.1.le) (right_mem_Icc.mpr h.1.le) h.1
  have hv := h.2.2 _ ⟨le_rfl,h.1⟩
  have he := h.2.1
  change P.z^2-P.height P.z*P.z+P.b<P.a-1+P.height P.z*P.z-2*P.z^2 at hv
  change P.a-1+P.height t*t-2*t^2=t^2-P.height t*t+P.b at he
  by_contra! hn
  have hj : 3*P.z+3*t≤2*P.height t := by linarith only [hn,h.1]
  linarith only [he,hv,mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr h.1.le),
    mul_le_mul_of_nonpos_right hs.le (h.1.le.trans ht)]

end Chambers.Sct.Base
