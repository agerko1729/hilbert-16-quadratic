import DuplexOdd261

/-! No single upper nest at a sink when both sides are
occupied. The shear to small nonnegative pressure proves
parity without making any assumption at multiple returns. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Parity
open Offset (Raw)
open Chambers.Fence.Fact Chambers.Affine
variable {p : Raw} {m n : Plane} {u : Shape} {b c : ℝ}

theorem even (h : u.Base) (hb : 0<b) (hw : b^2<u.width) (ht : b<u.start) : ¬Odd (u.F b) M := by
  let S := Icc 0 b
  have he (x : ℝ) (hx : x∈S) : Ends (u.curve x) M u.N :=
    h.ends ((pow_le_pow_left₀ hx.1 hx.2 2).trans_lt hw)
  have ht' (x : ℝ) (hx : x∈S) : tr (u.curve x).make M<0 := by
    rw [u.tm];exact sub_neg.mpr (hx.2.trans_lt ht)
  let : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Icc
  have hc : IsLocallyConstant (fun z : S => Odd (u.F z.val) M) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    have hh := stable (he z.val z.2) (ht' z.val z.2)
    filter_upwards [((u.cont.comp continuous_subtype_val).tendsto z).eventually hh] with a ha
    exact propext (ha (u.top _))
  intro ho
  have hl (x : ℝ) (hx : x∈S) : Carries (u.curve x) M := by
    have hh := hc.apply_eq_of_preconnectedSpace ⟨b,right_mem_Icc.mpr hb.le⟩ ⟨x,hx⟩
    exact (carries (he x hx)).mpr ((iff_of_eq hh).mp ho).live
  have h₀ : 0∈S := left_mem_Icc.mpr hb.le
  have hd : 0<u.d := (he 0 h₀).toOval.damping le_rfl zero_lt_one (hl 0 h₀)
  have hs : 0<u.stop := by
    unfold Shape.stop
    exact mul_pos h.right (add_pos hd (mul_pos (by linarith only [h.lo]) h.right))
  let a := min b u.stop
  have ha : a∈S := ⟨(lt_min hb hs).le,min_le_left _ _⟩
  have hn : 0≤tr (u.curve a).make u.N := by
    rw [u.tn _ h.right.ne'];exact div_nonneg (sub_nonneg.mpr (min_le_right _ _)) h.right.le
  exact (he a ha).absent (lt_min hb hs) (ht' a ha) hn (hl a ha)

theorem top_shape (h : u.Base) (hb : 0<b) (hw : b^2<u.width) (hf : u.F b∈U)
    (hs : (sizes (u.F b) M).2=1) : 0<tr (u.F b) M := by
  have hv := h.ends hw
  rcases lt_or_gt_of_ne (trace_ne_zero hf M hv.top hv.dm) with ht|ht
  · have hd : b<u.start := sub_neg.mp ((u.tm b).symm.trans_lt ht)
    exact (even h hb hw hd (single hv ht hf hs)).elim
  exact ht

theorem top (h : Ends p m n) (hb : 0<p.B) (hf : p.make∈U)
    (hs : (sizes p.make m).2=1) : 0<tr p.make m := by
  obtain ⟨u,b,a,hu,hw,ha,he,hg,h₁,_,ht,_⟩ := standardize h hf
  have hz := top_shape hu (he.symm ▸ mul_pos (mul_pos ha h.high) hb) hw hg.target_mem (h₁ ▸ hs)
  exact pos_of_mul_pos_right (hz.trans_eq ht) ha.le

theorem opp_sizes (p : Raw) (m : Plane) : sizes p.make m=sizes (opp p).make (-m) := by
  have he := (sizes_scale (by norm_num : (-1:ℝ)≠0) p.make m).trans ((opp_frame p).sizes_eq m)
  rw [show act (-Id2) m+0= -m by ext <;> simp [act,Id2]] at he
  exact he

theorem opp_joined (hf : p.make∈U) : JoinedIn U (-p.make) (opp p).make := by
  have he := opp_frame p
  rw [neg_one_smul] at he
  exact he.joined (by norm_num [determinant,wedge,Id2]) ((neg_U _).mpr hf)

theorem bot (h : Ends p m n) (hb : 0<p.B) (hf : p.make∈U)
    (hs : (sizes p.make n).2=1) : tr p.make n<0 := by
  have he := top h.opp hb (opp_joined hf).target_mem ((opp_sizes p n) ▸ hs)
  rw [opp_tr] at he;exact neg_pos.mp he

theorem present (hs : 0<(sizes p.make m).2) : Carries p m := by
  obtain ⟨G,hG⟩ := encard_pos.mp hs
  exact carries_iff.mpr ⟨G,hG.1.1,hG.2.2⟩
theorem both (h : Ends p m n) (ha : Carries p m) (hb : Carries p n) : 0<p.B := by
  by_contra! he
  have hv := h.toOval.damping he h.high ha
  have hw := h.opp.toOval.damping he h.opp.high hb.opp
  exact hv.not_gt (neg_pos.mp hw)

theorem reached (h : Ends p m n) (hf : p.make∈U)
    (hm : sizes p.make m=(2,1)) (hn : sizes p.make n=(2,1)) :
    Dual.Tied.Access (reflect p.make) (2,-1,-2) := by
  have hb := both h (present (by rw [hm];norm_num)) (present (by rw [hn];norm_num))
  have hx := top h hb hf (congrArg Prod.snd hm)
  have hy := bot h hb hf (congrArg Prod.snd hn)
  obtain ⟨u,b,a,hu,hw,ha,_,hg,h₁,_,ht,hs⟩ := standardize h hf
  have hv : Two.Active u b := by
    refine ⟨hu,hw,?_,?_⟩
    · exact sub_pos.mp ((mul_pos ha hx).trans_eq (ht.symm.trans (u.tm b)))
    have hc := (u.tn b hu.right.ne').symm.trans_lt (hs.trans_lt (mul_neg_of_pos_of_neg ha hy))
    by_contra! hi
    exact hc.not_ge (div_nonneg (sub_nonneg.mpr hi) hu.right.le)
  have he : (field (u.F b)).cycles.encard=2 := congrArg Prod.fst (h₁.symm.trans hm)
  exact (hv.reached hg.target_mem (by rw [he];norm_num)).prepend (orient_joined (false,true) hg)
end Chambers.Fence.Parity