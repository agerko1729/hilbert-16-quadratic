import SkiesMiddleDeck261

/-! Joining weak fields by raising or lowering the outer
root to a continuous section, then interpolating in an
open positive orthant. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median.Deck
open Chambers.Affine Trine
variable {x y : Point} {e : Bool} {w z : Data} {r s t : ℝ}
theorem Fit.path (ht : Fit e w) (h : Sheet w) : Lifted (sign e) w := by
  cases e
  · exact h.below ht
  exact h.above ht
theorem Domain.fiber (h : Domain x) (hr : left e x<r) (hrs : r≤s) (hst : s≤t)
    (ha : Fit e (atRoot e x r)) (hb : Fit e (atRoot e x t)) : Fit e (atRoot e x s) := by
  have h₁ := h.sheet hr
  have h₂ := h.sheet (hr.trans_le hrs)
  cases e
  · obtain ⟨_,_,_,hd,hp,_⟩ := (common false x s t).uniform
    rcases hb with hv|hv
    · left;rw [hp,a_val];rw [a_val] at hv;exact hst.trans_lt hv
    exact .inr (hd.trans_le hv)
  exact ha.trans_le ((common true x r s).grows h₁.h h₂.h (by rw [J_val];exact h 3) (by rwa [a_val,a_val]))
theorem cLeft {X : ℝ→Point} (h : Domain (X t)) (hx : ∀ i,ContinuousAt (fun t=>X t i) t) :
    ContinuousAt (fun t=>left e (X t)) t := by
  exact continuousAt_const.div (((hx 3).add ((hx 0).div (hx 1) (h 1).ne')).add
    (continuousAt_const.div ((hx 1).add (hx 2)) (add_pos (h 1) (h 2)).ne')) h.bound.ne'
theorem cCrest {X : ℝ→Point} (h : Domain (X t)) (hx : ∀ i,ContinuousAt (fun t=>X t i) t) :
    ContinuousAt (fun t=>crest e (X t)) t := by
  have hk : ContinuousAt (fun t=>1+X t 0) t := continuousAt_const.add (hx 0)
  have hh := (add_pos zero_lt_one (h 0)).ne'
  have hl := cLeft (e:=e) h hx
  cases e
  · exact hl.add (hx 1)
  exact (((hl.add ((hx 1).add (hx 2))).add ((hl.add (continuousAt_const.mul (hx 1))).div hk hh)).add
    (((continuousAt_const.mul hk).add continuousAt_const).div ((hx 3).mul hk) (mul_ne_zero (h 3).ne' hh)))
theorem cRoot {X : ℝ→Point} {R : ℝ→ℝ} (h : Domain (X t))
    (hx : ∀ i,ContinuousAt (fun t=>X t i) t) (hr : ContinuousAt R t) :
    Data.Smooth (fun t=>atRoot e (X t) (R t)) t := by
  have ha := hx 0;have hb := hx 1;have hu := hx 2
  have hl := cLeft (e:=e) h hx
  constructor <;> unfold atRoot cut <;> fun_prop

theorem Domain.join (h : Domain x) (hr : left e x<r) (hs : left e x<s)
    (ha : Fit e (atRoot e x r)) (hb : Fit e (atRoot e x s)) : Lane (sign e) (atRoot e x r) (atRoot e x s) := by
  wlog hv : r≤s generalizing r s
  · exact (this hs hr hb ha (not_le.mp hv).le).symm
  apply arc hv
  · exact fun _ _=>cRoot (X:=fun _=>x) h (fun _=>continuousAt_const) continuousAt_id
  · exact fun _ hz=>(h.sheet (hr.trans_le hz.1)).h
  exact fun _ hz=>(h.fiber hr hz.1 hz.2 ha hb).path (h.sheet (hr.trans_le hz.1))
def line (x y : Point) (t : ℝ) (i : Fin 4) := (1-t)*x i+t*y i
theorem Domain.link (h : Domain x) (g : Domain y) :
    Lane (sign e) (atRoot e x (crest e x)) (atRoot e y (crest e y)) := by
  let X := line x y
  have hc (t : ℝ) (i : Fin 4) : ContinuousAt (fun t=>X t i) t := by unfold X line;fun_prop
  have hd (t : ℝ) (ht : t∈Icc 0 1) : Domain (X t) := by
    intro i;unfold X line
    rcases ht.1.eq_or_lt with ha|ha
    · rw [←ha];simpa using h i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (h i).le) (mul_pos ha (g i))
  have he := arc (a:=sign e) (g:=fun t=>atRoot e (X t) (crest e (X t))) zero_le_one
    (fun t ht=>cRoot (hd t ht) (hc t) (cCrest (hd t ht) (hc t)))
    (fun t ht=>((hd t ht).sheet (hd t ht).stands).h)
    (fun t ht=>(hd t ht).fit.path ((hd t ht).sheet (hd t ht).stands))
  have h₀ : X 0=x := by ext; simp [X,line]
  have h₁ : X 1=y := by ext; simp [X,line]
  simpa only [h₀,h₁] using he
theorem Fit.raised (he : Fit e w) (h : Sheet w) :
    Lane (sign e) w (atRoot e (encode e w) (crest e (encode e w))) := by
  have hd := domain h he
  have hv : left e (encode e w)<a w := by rw [left_id];exact b_lt h.h
  have ht := hd.join hv hd.stands (by rwa [encoded e h]) hd.fit
  rwa [encoded e h] at ht
theorem joined (h : Sheet w) (g : Sheet z) (he : Fit e w) (hg : Fit e z) :
    Lane (sign e) w z :=
  (he.raised h).trans (((domain h he).link (domain g hg)).trans (hg.raised g).symm)
end Chambers.Skies.Median.Deck