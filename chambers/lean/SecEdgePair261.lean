import SecTips261

/-! The two sectors of the transverse wall. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Face
open Base
variable {k u r t a b : ℝ} {f g : Coeff} {p : Plane} {P : Base}
def blend (x y t : ℝ) := (1-t)*x+t*y

theorem positive (ht : t∈Icc (0:ℝ) 1) (ha : 0<a) (hb : 0<b) : 0<blend a b t := by
  rcases ht.2.eq_or_lt with rfl|hi
  · simpa [blend]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hi) ha) (mul_nonneg ht.1 hb.le)

theorem Inside.upward (h : Inside k u) (hk : 1<k) (ht : t∈Icc (0:ℝ) 1) :
    Inside (blend k 2 t) (blend u 1 t) ∧ blend k 2 t≠1 := by
  have hh := positive ht (sub_pos.mpr hk) one_pos
  have hb : 1<blend k 2 t := by unfold blend at *;linarith only [hh]
  refine ⟨⟨zero_lt_one.trans hb,positive ht h.upos one_pos,?_,?_,?_⟩,hb.ne'⟩
  · have he := positive ht h.det (by norm_num : (0:ℝ)<2)
    unfold D blend at *;linarith only [he]
  · have he := positive ht (sub_pos.mpr h.a) (by norm_num : (0:ℝ)<2)
    unfold blend at *;linarith only [he]
  exact hb.trans_le (le_add_of_nonneg_right (sq_nonneg _))

theorem Inside.lowering (h : Inside k u) (hk : k<1) (ht : t∈Icc (0:ℝ) 1) :
    Inside k (blend u 1 t) := by
  have hu := positive ht h.upos one_pos
  refine ⟨h.kpos,hu,by unfold D;linarith only [hu,hk],?_,?_⟩
  · have he := positive ht (sub_pos.mpr h.a) h.kpos
    unfold blend at *;linarith only [he]
  rcases le_total u 1 with hu|hu
  · have he : u≤blend u 1 t := by unfold blend;linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hu)]
    exact h.v.trans_le (add_le_add_right (pow_le_pow_left₀ h.upos.le he 2) k)
  have he : 1≤blend u 1 t := by unfold blend;linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu)]
  nlinarith only [h.kpos,he]

theorem flat (h : 0<k) (hk : k<1) (ht : t∈Icc (0:ℝ) 1) :
    Inside (blend k (1/2) t) 1 ∧ blend k (1/2) t≠1 := by
  have hp := positive ht h (by norm_num : (0:ℝ)<1/2)
  have he := positive ht (sub_pos.mpr hk) (by norm_num : (0:ℝ)<1/2)
  have hn : blend k (1/2) t<1 := by unfold blend at *;linarith only [he]
  exact ⟨⟨hp,one_pos,by unfold D;linarith only [hn],by linarith only [hp],by linarith only [hp]⟩,hn.ne⟩

def anchor (b : Bool) : Plane := (if b then 2 else 1/2,1)

theorem anchor_good (b : Bool) : Inside (anchor b).1 (anchor b).2 ∧ (anchor b).1≠1 := by
  cases b <;> constructor <;> first | (constructor <;> norm_num [D,anchor]) | norm_num [anchor]

theorem Inside.reaches (h : Inside k u) (hn : k≠1) (hf : leads (k,u) f) :
    ∃ b, leads (anchor b) f := by
  rcases lt_or_gt_of_ne hn with hk|hk
  · have h₁ : leads (k,u) f ↔ leads (k,1) f := by
      simpa [blend] using leads.line (f:=f) (fun t => (k,blend u 1 t))
        (by unfold blend;fun_prop) (fun t ht => ⟨h.lowering hk ht,hn⟩)
    have h₂ : leads (k,1) f ↔ leads (anchor false) f := by
      simpa [blend,anchor] using leads.line (f:=f) (fun t => (blend k (1/2) t,1))
        (by unfold blend;fun_prop) (fun t ht => flat h.kpos hk ht)
    exact ⟨false,h₂.mp (h₁.mp hf)⟩
  have he : leads (k,u) f ↔ leads (anchor true) f := by
    simpa [blend,anchor] using leads.line (f:=f) (fun t => (blend k 2 t,blend u 1 t))
      (by unfold blend;fun_prop) (fun t ht => h.upward hk ht)
  exact ⟨true,he.mp hf⟩

def reaches (f : Coeff) := ∃ b,leads (anchor b) f

theorem edge_reaches (he : P.Edge) (hf : P.Holds f) : reaches f := by
  obtain ⟨k,hk,hh⟩ := coordinate he.valid he.positive he.zero
  have hd : 0<(1-k)*P.r := by
    have h := congrArg Base.d hh
    rw [trace] at h
    exact h ▸ he.positive
  have hn : k≠1 := by rintro rfl;simp at hd
  have hu : tip (k,P.u) (P.r/(1-k))=P := by
    unfold tip
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hn.symm)]
    exact hh.symm
  exact hk.reaches hn ⟨P.r/(1-k),by rw [hu];exact he,by rw [hu];exact hf⟩

theorem same_anchor {b : Bool} (hf : leads (anchor b) f) (hg : leads (anchor b) g) : JoinedIn U f g := by
  obtain ⟨t,ht,hf⟩ := hf
  exact hf.join (hg.holds (anchor_good b).1 ht) ht

end Chambers.SecPair.Face
