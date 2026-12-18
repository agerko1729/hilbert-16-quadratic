import SctObtain261
import SctRoot261

/-! Raising the secant coefficient a preserves all
    weak-attractor tests with positive saddle trace. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
variable {P : Base}

theorem Valid.strong_gap (h : P.Valid) (hd : 0<P.d) (hf : P.first<0) : P.d<P.h := by
  have ha := h.gap.1
  have hb := h.gap.bpos
  unfold first SecWeak.ell at hf
  have hp : 0<P.a+2*P.b-1 := by
    by_contra! hn
    have hh : -P.h<P.a+P.b := by nlinarith only [ha,hb,h.gap.2,sq_nonneg (P.a-P.b)]
    have hv : -(P.a+2*P.b-1)*(-P.h)≤ -(P.a+2*P.b-1)*(P.a+3*P.b) :=
      mul_le_mul_of_nonneg_left (by linarith only [hh,hb]) (neg_nonneg.mpr hn)
    have hu : P.d<1-P.a-2*P.b := by
      apply lt_of_mul_lt_mul_right _ (show 0≤P.a+3*P.b by linarith only [ha,hb])
      linarith only [hf,hv]
    have hd' : P.d<1 := by linarith only [ha,hb,hu]
    have hk := h.middle
    unfold k w at hk
    nlinarith only [hk,hb,hu,sq_nonneg (P.z-P.d),sq_nonneg P.z,mul_lt_mul_of_pos_left hd' hd]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hf,mul_pos (show 0<P.b+1 by linarith only [hb]) hd]

end Chambers.Sct.Base
namespace Chambers.Sct.RawBase
variable {r : RawBase} {f : Coeff}
abbrev Wall := ℝ×Plane
def board (a : ℝ) (p : Wall) : RawBase := ((a,p.1),p.2)
def face (r : RawBase) : Wall := (r.1.2,r.2)
def wide (p : Wall) := 0<p.1 ∧ 0<p.2.2 ∧ p.2.2<p.2.1
structure Excellent (r : RawBase) : Prop where
  well : wide (face r)
  gap : SecWeak.Gap r.1.1 r.1.2 (-r.2.1)
  first : SecWeak.ell r.1.1 r.1.2 r.2.1 r.2.2<0
  off : ∃ x> (0:ℝ), r.poly x<0

theorem excellent {P : Base} (h : P.Valid) (hd : 0<P.d) (hf : P.first<0) : Excellent P.1 := by
  obtain ⟨x,hx,hv⟩ := ((eventually_mem_nhdsWithin (s:=Ioi P.z)).and h.root.both.2).exists
  exact ⟨⟨h.gap.bpos,hd,h.strong_gap hd hf⟩,h.gap,hf,_,h.pos.trans hx,hv⟩

theorem Excellent.root (h : r.Excellent) : r.root r.pick ∧ 0<r.pick := by
  obtain ⟨x,hx,he⟩ := h.off
  have hz : 0<r.poly 0 := by
    simpa [poly,embed,Base.cubic,Base.h,Base.d,face] using sub_pos.mpr h.well.2.2
  obtain ⟨z,hz,h⟩ := descend hx hz he
  rw [h.picked]
  exact ⟨h,hz.1⟩

theorem Excellent.valid (h : r.Excellent) : r.lift.Valid := h.root.1.valid h.root.2 h.gap
theorem Excellent.support (h : r.Excellent) : r.lift.Supported := h.valid.supported h.well.2.1 h.first

theorem Excellent.grows {p : Wall} {a b : ℝ} (h : (board a p).Excellent) (he : a≤b) :
    (board b p).Excellent := by
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨hA,hG⟩,hf,x,hx,hi⟩ := h
  change 0<p.1 at h₁
  change p.2.2<p.2.1 at h₃
  refine ⟨⟨h₁,h₂,h₃⟩,⟨hA.trans_le he,?_⟩,?_,x,hx,?_⟩
  · unfold board at hG ⊢
    linarith only [hG,mul_le_mul_of_nonneg_right he h₁.le]
  · unfold board SecWeak.ell at hf ⊢
    linarith only [hf,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h₃.le)]
  unfold poly embed board Base.cubic Base.a Base.b Base.h Base.d at hi ⊢
  linarith only [hi,mul_le_mul_of_nonneg_right he hx.le]

def height (p : Wall) :=
  1+max 0 (max (p.2.1^2/(4*p.1)) (max ((3*p.1*p.2.2-(2*p.1-1)*p.2.1)/(p.2.1-p.2.2))
    (2+p.1+p.2.1-2*p.2.2)))

theorem wide.height {p : Wall} (h : wide p) : (board (height p) p).Excellent := by
  let a := RawBase.height p
  have hh : max 0 (max (p.2.1^2/(4*p.1)) (max ((3*p.1*p.2.2-(2*p.1-1)*p.2.1)/(p.2.1-p.2.2))
    (2+p.1+p.2.1-2*p.2.2)))<a := lt_one_add _
  rw [max_lt_iff,max_lt_iff,max_lt_iff] at hh
  have hv := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) h.1)).mp hh.2.1
  have hu := (div_lt_iff₀ (sub_pos.mpr h.2.2)).mp hh.2.2.1
  change (board a p).Excellent
  refine ⟨h,⟨hh.1,?_⟩,?_,1,one_pos,?_⟩
  · unfold board;linarith only [hv]
  · unfold board SecWeak.ell;linarith only [hu]
  unfold board poly embed Base.cubic Base.a Base.b Base.h Base.d
  linarith only [hh.2.2.2]

theorem wide.cont {p : Wall} (h : wide p) : ContinuousAt RawBase.height p := by
  have hh : 4*p.1≠0 := mul_ne_zero (by norm_num) h.1.ne'
  have hv := (sub_pos.mpr h.2.2).ne'
  unfold RawBase.height;fun_prop (disch:=assumption)

end Chambers.Sct.RawBase
