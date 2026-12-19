import SkiesMiddleCarry261

/-! All double nests which project to nonnegative
weak saddle trace are joined. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {w z : Data}

theorem Common.rises (hc : Common w z) (h : w.Roots) (g : z.Roots) (hj : 0<J w)
    (ha : a w<a z) : L w<L z := by
  have hu := (posJ h hj).2
  let d := w.k*(u w-b w)+2*w.C
  have hd : 0<d := add_pos (mul_pos h.posK (sub_pos.mpr hu)) (mul_pos (by norm_num) h.hC)
  have he (p : Data) (hp : p.Roots) (hd : Common p w) :
      rise w*(L p+1)=w.k*a p*J w-d*J w+w.k-d*(1/a p) := by
    have ht := H_val hp
    rw [hd.k,hd.C,hd.uniform.1,hd.uniform.2.1,show rise p=rise w by unfold rise;rw [hd.k]] at ht
    rw [L,sub_add_cancel,←mul_assoc,ht,hd.uniform.2.2.2.1]
    unfold d
    field_simp [(posA hp).ne'];ring
  have hp := he w h ⟨rfl,rfl,rfl,rfl⟩
  have hq := he z g ⟨hc.k.symm,hc.C.symm,hc.B.symm,hc.v.symm⟩
  apply lt_of_mul_lt_mul_left _ (rise_pos h).le
  linarith only [hp,hq,mul_lt_mul_of_pos_left ha (mul_pos h.posK hj),
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (posA h) ha.le) hd.le]


theorem Works.not_high (h : Works w) (hw : w.Roots) : L w≤0 := by
  have he := h.choose_spec.not_positive
  rw [rate_ell,coeff hw] at he
  exact nonpos_of_mul_nonpos_right he (mul_pos hw.hC (span_pos hw))
theorem Sheet.reach (h : Sheet w) (hl : lip w≤a w) (hv : L w<0) : Works w := by
  apply sufficient h.h h.hs _ hl
  rw [coeff h.h]
  exact mul_neg_of_pos_of_neg (mul_pos h.h.hC (span_pos h.h)) hv
namespace Deck
variable {x y : Point} {s t : ℝ} {f : Coeff}
def ridge (x : Point) := left false x + (x 1+x 2)+(left false x+2*x 1)/(1+x 0)
def platform (x : Point) := atRoot false x (ridge x)
theorem bare (h : Sheet w) : Domain (encode false w) := by
  intro i;fin_cases i
  · exact sub_pos.mpr h.h.k
  · exact h.h.hC
  · exact h.h.v
  simpa [encode,bit] using sub_pos.mpr ((gapJ h.h).mp h.hs)
@[simp] theorem ridge_val : lip (atRoot false x s)=ridge x := by
  rw [lip,b_val];rfl
@[simp] theorem ridge_of (h : Sheet w) : ridge (encode false w)=lip w :=
  ridge_val.symm.trans (congrArg lip (encoded false h))
theorem Domain.feasible (h : Domain x) : left false x<ridge x := by
  have he := lip_lt (h.sheet (lt_add_one (left false x))).h
  rwa [b_val,ridge_val] at he
theorem Domain.cap (h : Domain x) : Works (platform x) := by
  have he : a (platform x)=lip (platform x) := by simp [platform]
  have hv := h.sheet h.feasible
  exact hv.reach he.ge (weak_edge hv he)
theorem Domain.rest (h : Domain x) (ht : Works (atRoot false x t)) (hs : s∈Icc (ridge x) t) :
    Works (atRoot false x s) := by
  rcases hs.2.eq_or_lt with rfl|hv
  · exact ht
  have hl := h.feasible.trans_le hs.1
  have hp := h.sheet hl
  have hq := h.sheet (hl.trans hv)
  apply hp.reach (by rw [ridge_val,a_val];exact hs.1)
  rcases le_or_gt (J (atRoot false x s)) 0 with hh|hh
  · exact hp.low_neg (.inr hh)
  exact ((common false x s t).rises hp.h hq.h hh (by rwa [a_val,a_val])).trans_le (ht.not_high hq.h)
theorem cPlatform {X : ℝ→Point} (h : Domain (X t)) (hx : ∀ i,ContinuousAt (fun t=>X t i) t) :
    Data.Smooth (fun t=>platform (X t)) t := by
  apply cRoot h hx
  have hk : ContinuousAt (fun t=>1+X t 0) t := continuousAt_const.add (hx 0)
  have hh := (add_pos zero_lt_one (h 0)).ne'
  have hb := cLeft (e:=false) h hx
  exact (hb.add ((hx 1).add (hx 2))).add ((hb.add (continuousAt_const.mul (hx 1))).div hk hh)
theorem Domain.slide (h : Domain x) (g : Domain y) : Carries (platform x) f↔Carries (platform y) f := by
  let X := line x y
  have hc (t : ℝ) (i : Fin 4) : ContinuousAt (fun t=>X t i) t := by unfold X line;fun_prop
  have hd (t : ℝ) (ht : t∈Icc 0 1) : Domain (X t) := by
    intro i;unfold X line
    rcases ht.1.eq_or_lt with ha|ha
    · rw [←ha];simpa using h i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (h i).le) (mul_pos ha (g i))

  have he := carry_arc (f:=f) (F:=fun t=>platform (X t)) zero_le_one
    (fun t ht=>cPlatform (hd t ht) (hc t)) (fun t ht=>(hd t ht).cap)
  have h₀ : X 0=x := by ext; simp [X,line]
  have h₁ : X 1=y := by ext; simp [X,line]
  simpa only [h₀,h₁] using he
theorem down (h : Sheet w) (hw : Works w) (hl : lip w≤a w) :
    Carries w f↔Carries (platform (encode false w)) f := by
  let x := encode false w
  have hd := bare h
  have he : atRoot false x (a w)=w := encoded false h
  have hu : ridge x≤a w := (ridge_of h).trans_le hl
  have hf := carry_arc (f:=f) (F:=atRoot false x) hu
    (fun _ _=>cRoot (X:=fun _=>x) hd (fun _=>continuousAt_const) continuousAt_id)
    (fun _ hv=>hd.rest (by rwa [he]) hv)
  rw [he] at hf
  exact hf.symm
end Deck
end Chambers.Skies.Median