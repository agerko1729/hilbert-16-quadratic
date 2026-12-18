import TrioRotate261

/-! If both secants turn in the same sense, take the first
alignment along the common pencil of rotations. -/
open Set
noncomputable section
namespace Chambers.AlignTrio
open Chambers.Affine Wheel
variable {a b c d t z : ℝ} {p q v : Plane} {f g : Coeff}

theorem trace_path (p : Plane) (z : ℝ) :
    tr (path f a b c d t) p = (1-t+t*(c-z))*tr f p + t*tr (turn f a b z d) p := by
  rw [←trace_jac,←trace_jac,←trace_jac,path,turn,turn,Node.jac_left,Node.jac_left]
  unfold trace compose matrix act
  ring

theorem angle_path (p : Plane) (z : ℝ) :
    ang (path f a b c d t) p = (1-t+t*(c-z))*ang f p + t*ang (turn f a b z d) p := by
  unfold path turn ang
  rw [SaddleForm.left_spec,SaddleForm.left_spec]
  unfold matrix act; ring

theorem signed_hand (h : Correct g p q) (hs : d*ang g (q-p) ≤ 0) (hd : d ≠ 0)
    (ha : v = p ∨ v = q) (hf : Node.Focus (jac g v)) : 0 < handed g v*d := by
  let w := q-p
  have hv := sub_ne_zero.mpr h.ne
  have ht : 0 < (jac g v).1.2*wedge w (act (jac g v) w) := hf.sign hv
  obtain ⟨hp,hq⟩ := Chart.secant h.1.1 h.2.1
  have he : 0 < handed g v*(-ang g (q-p)) := by
    unfold handed
    rcases ha with rfl|rfl
    · rw [hp] at ht
      have hu := mul_pos h.1.2.2 ht
      unfold w wedge at hu
      simp [ang] at hu ⊢
      linarith only [hu]
    rw [hq] at ht
    have hu := mul_pos (neg_pos.mpr h.2.2.2) ht
    unfold w wedge at hu
    simp [ang] at hu ⊢
    linarith only [hu]
  have hg : d*ang g (q-p) ≠ 0 :=
    mul_ne_zero hd (neg_ne_zero.mp (right_ne_zero_of_mul he.ne'))
  have hj : 0 < (handed g v*d)*(ang g (q-p))^2 := by
    linarith only [mul_pos he (neg_pos.mpr (hs.lt_of_ne hg))]
  exact pos_of_mul_pos_left hj (sq_nonneg _)

def Aim (f : Coeff) (a b z d : ℝ) (p q : Plane) :=
  Correct f p q ∧ d*ang f (q-p) < 0 ∧ Correct (turn f a b z d) p q ∧
    ang (turn f a b z d) (q-p) = 0

theorem Aim.at_time (h : Aim f a b z d p q) (hb : b^2 < 4*a) (ht : t ∈ Ioc 0 1) (hz : z ≤ c) :
    Correct (path f a b c d t) p q ∧ d*ang (path f a b c d t) (q-p) ≤ 0 := by
  have hd := direct (c:=1-t+t*c) hb (mul_ne_zero ht.1.ne' (left_ne_zero_of_mul h.2.1.ne))
  have he : zeros (path f a b c d t) = zeros f := Node.left_zeros hd.ne' _
  have hs : 0 ≤ 1-t+t*(c-z) := add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1.le (sub_nonneg.mpr hz))
  have hu (v : Plane) (hv : 0 < det f v) : 0 < det (path f a b c d t) v := by
    rw [path,turn,SaddleForm.det_left]; exact mul_pos hd hv
  refine ⟨⟨⟨he.symm.subset h.1.1.1,hu _ h.1.1.2.1,?_⟩,
    ⟨he.symm.subset h.1.2.1,hu _ h.1.2.2.1,?_⟩⟩,?_⟩
  · rw [trace_path _ z]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs h.1.1.2.2.le) (mul_pos ht.1 h.2.2.1.1.2.2)
  · rw [trace_path _ z]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hs h.1.2.2.2.le)
      (mul_neg_of_pos_of_neg ht.1 h.2.2.1.2.2.2)
  rw [angle_path _ z,h.2.2.2,mul_zero,add_zero,mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos hs h.2.1.le

theorem move (hf : f ∈ U) (ho : NoOrbit f) (han : angularTag f = 1)
    (ha : Node.Factored f a b) (hb : b^2 < 4*a) (hd : d ≠ 0)
    (hmark : ∀ v ∈ Chart.marks f, ∃ z ≤ c, ∃ p q, Aim f a b z d p q ∧ (v = p ∨ v = q)) :
    JoinedIn U f (turn f a b c d) := by
  apply JoinedIn.ofLine (cont f a b c d).continuousOn (start _ _ _ _ _) (finish _ _ _ _ _)
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with ht'|ht'
  · rwa [←ht',start]
  let g := path f a b c d t
  let M := matrix a b (1-t+t*c) (t*d)
  have hm : 0 < determinant M := direct hb (mul_ne_zero ht'.ne' hd)
  have he : zeros g = zeros f := Node.left_zeros hm.ne' _
  have hD (v : Plane) : det g v = determinant M * det f v := SaddleForm.det_left _ _ _
  have hlead : LeadingRegular g := Node.left_regular hm.ne' (regular_of_mem hf)
  have hdelta : delta g < 0 := Node.factored_delta (factor ha) hb hlead
  have htag : angularTag g = 1 := ite_eq_right hdelta.not_gt
  have hin := infinity_regular hlead hdelta.ne
  have hm' (v : Plane) (hv : vel g v = 0) (hh : 0 < det g v) :
      0 < det f v ∧ 0 < tr f v*tr g v ∧ (Node.Focus (jac g v) → StrictAt f g v) := by
    have hpos := pos_of_mul_pos_right (hD _ ▸ hh) hm.le
    obtain ⟨z,hz,p,q,h,hpq⟩ := hmark v ⟨he.subset hv,hpos⟩
    obtain ⟨hg,hk⟩ := h.at_time hb ⟨ht',ht.2⟩ hz
    refine ⟨hpos,?_,?_⟩
    · rcases hpq with rfl|rfl
      · exact mul_pos h.1.1.2.2 hg.1.2.2
      exact mul_pos_of_neg_of_neg h.1.2.2.2 hg.2.2.2
    intro hF x w hn
    have hss := signed_hand hg hk hd hpq hF
    have hh : hom g x w = act M (hom f x w) := SaddleForm.left_spec _ _ _ _
    have hw : hom f x w ≠ 0 := by intro e; rw [hh,e,act_zero] at hn; contradiction
    rw [hh]; unfold M; rw [sign]
    have he' : 0 < t*(handed g v*d)*Node.Q a b (hom f x w) := mul_pos (mul_pos ht' hss) (Node.Q_pos hb hw)
    linarith only [he']
  have ha : ¬badFinite g := by
    rintro ⟨v,hv,hk|⟨hk,ht⟩⟩
    · rw [hD] at hk; exact mul_ne_zero hm.ne' (simple_of_mem hf _ (he.subset hv)) hk
    exact right_ne_zero_of_mul (hm' v hv hk).2.1.ne' ht
  have hc : Compare f g := by
    refine ⟨hf,ho,he,ha,hin,?_⟩
    intro v hv hF
    obtain ⟨hD,hT,hU⟩ := hm' _ hv (focus_index hF)
    refine ⟨hD,hT,fun q => ?_⟩
    by_cases hz : vel g q = 0
    · simp [hz,wedge]
    exact (hU hF _ 1 hz).le
  exact hc.one_direction han htag (fun v hv hF => (hm' _ hv (focus_index hF)).2.2 hF)

end Chambers.AlignTrio
