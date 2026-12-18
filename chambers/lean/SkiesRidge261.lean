import SkiesNetBox261

/-! Motion toward a limiting invariant horizontal line.
At each finite step the saddle moves toward the western mark. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
variable (w : Data) (t : ℝ)

def Wlimit := (w.k+1)*w.A^2-w.k*(w.B+w.C)*w.A+w.k*w.B*w.C
def Elimit := (w.k+1)*w.v^2+w.k*(w.B+w.C)*w.v+w.k*w.B*w.C
theorem Wtrace : w.d=w.excess-w.Wlimit := by unfold excess Wlimit phase m tilt₀ N;ring
theorem Etrace : w.U₂ w.v=w.Elimit-w.excess := by unfold excess Elimit phase U₂ m tilt₀ N;ring

def weave (k A B C v X : ℝ) : Data := ⟨k,A,B,C,v,X-((k+1)*A^2-k*(B+C)*A+k*B*C)⟩
theorem weave_excess (k A B C v X : ℝ) : (weave k A B C v X).excess=X := by
  unfold excess phase m tilt₀ N weave;ring
theorem weave_id : weave w.k w.A w.B w.C w.v w.excess=w := by
  change {w with d:=w.excess-w.Wlimit}=w;rw [←w.Wtrace]

def amp := (1+w.v*t)*(1-w.A*t)
def further := (1+w.v*t)*w.A
def lesser := (1-w.A*t)*w.v
def spanS := w.B+w.C+(w.A*w.v-w.B*w.C)*t
def spanP := w.B*w.C*w.amp t
def splitRoot := Real.sqrt ((w.spanS t)^2-4*w.spanP t)
def upperRoot := (w.spanS t+w.splitRoot t)/2
def lowerRoot := (w.spanS t-w.splitRoot t)/2
def splitPoly (x : ℝ) := x^2-w.spanS t*x+w.spanP t
def guide := w.B*w.amp t/(1-w.B*t)
def ridge (X : ℝ) := weave w.k (w.further t) (w.upperRoot t) (w.lowerRoot t) (w.lesser t) (w.amp t*X)
def grade := w.Elimit-w.v*t*(w.Elimit+w.A*w.v)/(1+w.v*t)
def trackEast := w.ridge t (min w.excess (w.grade t))
theorem span_id : w.upperRoot t+w.lowerRoot t=w.spanS t := by unfold upperRoot lowerRoot;ring
theorem amp_prod : w.further t*w.lesser t=w.A*w.v*w.amp t := by unfold further lesser amp;ring
theorem ridge_excess (X : ℝ) : (w.ridge t X).excess=w.amp t*X := weave_excess _ _ _ _ _ _
theorem end_large : w.splitPoly t (w.further t)=(1+w.v*t)*(w.A-w.B)*(w.A-w.C) := by
  unfold splitPoly spanS spanP amp further;ring
theorem zero_span (h : w.C<w.B) : w.upperRoot 0=w.B ∧ w.lowerRoot 0=w.C := by
  have he : w.splitRoot 0=w.B-w.C := by
    unfold splitRoot spanS spanP amp
    rw [show (w.B+w.C+(w.A*w.v-w.B*w.C)*0)^2-4*(w.B*w.C*((1+w.v*0)*(1-w.A*0)))=(w.B-w.C)^2 by ring,
      Real.sqrt_sq (sub_pos.mpr h).le]
  simp [upperRoot,lowerRoot,spanS,he]

namespace Roots
variable {w t} (h : w.Roots) {X : ℝ}
include h

theorem start_amp (ht : 0≤t) : 0<1+w.v*t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h.v.le ht)
theorem stop_amp (ht : t<1/w.A) : 0<1-w.A*t := by linarith only [(lt_div_iff₀ h.posA).mp ht]
theorem boost (ht : t∈Ico 0 (1/w.A)) : 0<w.amp t := mul_pos (h.start_amp ht.1) (h.stop_amp ht.2)
theorem moveB (ht : t<1/w.A) : 0<1-w.B*t := by
  have he := ht.trans (one_div_lt_one_div_of_lt h.posB h.hA)
  linarith only [(lt_div_iff₀ h.posB).mp he]

theorem root_gap (ht : t∈Ioo 0 (1/w.A)) :
    0<w.guide t ∧ w.guide t<w.further t ∧ w.splitPoly t (w.guide t)<0 := by
  have hb := h.moveB ht.2
  have ha := h.boost ⟨ht.1.le,ht.2⟩
  refine ⟨div_pos (mul_pos h.posB ha) hb, (div_lt_iff₀ hb).mpr ?_,?_⟩
  · unfold further amp
    linarith only [mul_pos (h.start_amp ht.1.le) (sub_pos.mpr h.hA)]
  have he : w.splitPoly t (w.guide t)*(1-w.B*t)^2 =
      -(t*w.amp t*w.B*(w.A-w.B)*(w.v+w.B)) := by
    unfold splitPoly guide
    field_simp [hb.ne']
    unfold spanS spanP amp;ring
  exact neg_of_mul_neg_left (he.trans_lt (neg_neg_of_pos (mul_pos (mul_pos
    (mul_pos (mul_pos ht.1 ha) h.posB) (sub_pos.mpr h.hA)) (add_pos h.v h.posB)))) (sq_nonneg _)

theorem root_disc (ht : t∈Ico 0 (1/w.A)) : 0<(w.spanS t)^2-4*w.spanP t := by
  rcases ht.1.eq_or_lt with he|he
  · rw [←he];unfold spanS spanP amp;linarith only [sq_pos_of_pos (sub_pos.mpr h.hB)]
  have hg := (h.root_gap ⟨he,ht.2⟩).2.2
  unfold splitPoly at hg
  linarith only [hg,sq_nonneg (2*w.guide t-w.spanS t)]

theorem prod_id (ht : t∈Ico 0 (1/w.A)) : w.upperRoot t*w.lowerRoot t=w.spanP t := by
  have he : (w.splitRoot t)^2=(w.spanS t)^2-4*w.spanP t := Real.sq_sqrt (h.root_disc ht).le
  unfold upperRoot lowerRoot;linarith only [he]
theorem split_poly (ht : t∈Ico 0 (1/w.A)) (z : ℝ) :
    w.splitPoly t z=(z-w.upperRoot t)*(z-w.lowerRoot t) := by
  unfold splitPoly;rw [←w.span_id,←h.prod_id ht];ring

theorem split_order (ht : t∈Ioo 0 (1/w.A)) :
    w.lowerRoot t<w.guide t ∧ w.guide t<w.upperRoot t ∧ w.upperRoot t<w.further t := by
  obtain ⟨ha,hb,hc⟩ := h.root_gap ht
  have hj : t∈Ico 0 (1/w.A) := ⟨ht.1.le,ht.2⟩
  have hu : w.lowerRoot t<w.upperRoot t := by
    unfold upperRoot lowerRoot;linarith only [show 0<w.splitRoot t from Real.sqrt_pos.mpr (h.root_disc hj)]
  rw [h.split_poly hj] at hc
  rcases mul_neg_iff.mp hc with hc|hc
  · linarith only [hu,hc.1,hc.2]
  have hv : 0<w.splitPoly t (w.further t) := by
    rw [end_large];exact mul_pos (mul_pos (h.start_amp hj.1) (sub_pos.mpr h.hA)) (sub_pos.mpr (h.hB.trans h.hA))
  rw [h.split_poly hj] at hv
  exact ⟨sub_pos.mp hc.2,sub_neg.mp hc.1,
    sub_pos.mp (pos_of_mul_pos_left hv (sub_nonneg.mpr ((sub_pos.mp hc.2).trans hb).le))⟩

theorem ridge_good (ht : t∈Ico 0 (1/w.A)) : (w.ridge t X).Roots := by
  rcases ht.1.eq_or_lt with he|he
  · rw [←he];unfold ridge
    rw [(w.zero_span h.hB).1,(w.zero_span h.hB).2]
    simp only [further,lesser,mul_zero,add_zero,sub_zero,one_mul]
    exact ⟨h.k,h.hA,h.hB,h.hC,h.v⟩
  have ha := h.split_order ⟨he,ht.2⟩
  have hb := (h.root_gap ⟨he,ht.2⟩).1.trans ha.2.1
  have hc : 0<w.spanP t := mul_pos (mul_pos h.posB h.hC) (h.boost ht)
  exact ⟨h.k,ha.2.2,ha.1.trans ha.2.1,pos_of_mul_pos_right ((h.prod_id ht).symm ▸ hc) hb.le,
    mul_pos (h.stop_amp ht.2) h.v⟩

end Roots
end Chambers.Trine.Data