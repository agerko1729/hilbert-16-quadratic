import PartialWithin261

/-! Extrema of two linear coordinates on a directed rim. This
avoids a convexity assumption at moving saddle vertices. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p q : Plane} {s t : ℝ}

theorem step (h : localArc f K p) (l : ℝ) :
    ∃ z : ℝ → Plane, z 0 = p ∧ (∀ t, z t ∈ K) ∧ HasDerivAt z (l • vel f p) 0 := by
  obtain ⟨z,hz,hw,he,hs⟩ := h
  let r := l/(z 0).2
  have hx : HasDerivAt (fun t : ℝ => r*t) r 0 := by simpa using (hasDerivAt_id' 0).const_mul r
  have ht := (hz.affine_rate hw.ne').scomp_of_eq 0 hx (by simp)
  have he' : r*(z 0).2 = l := div_mul_cancel₀ _ hw.ne'
  rw [he,smul_smul,he'] at ht
  exact ⟨_,by simpa using he,fun _ => hs _,ht⟩

theorem steps_up {w : ℝ → ℝ} {a b : ℝ} (h : HasDerivAt w a 0)
    (he : w 0 = b) (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0:ℝ), b < w t := by
  have hh := rising_sign (u:=fun t => w t-b) ((h.sub_const b).deriv.symm ▸ ha) (sub_eq_zero.mpr he)
  exact hh.1.mono (fun _ h => sub_pos.mp h)

theorem steps_down {w : ℝ → ℝ} {a b : ℝ} (h : HasDerivAt w a 0)
    (he : w 0 = b) (ha : a < 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), w t < b :=
  (steps_up h.neg (congrArg Neg.neg he) (neg_pos.mpr ha)).mono (fun _ h => neg_lt_neg_iff.mp h)

structure Rail (g : Coeff) where
  m : ℝ
  b : ℝ
  c : ℝ
  skew : m ≠ 0
  width : 0 < b
  scale : 0 < c
  field : ∀ p, (vel g p).1 = -c*p.2*(p.1+b-m*p.2)
  knots : ∀ p, vel g p = 0 → det g p < 0 → p.1+b-m*p.2 = 0

namespace Rail
variable (r : Rail g)
def S (p : Plane) := r.m*p.2
def L (p : Plane) := p.1+r.b-r.S p
def V (_ : Rail g) (p : Plane) := (vel g p).2
def U (p : Plane) := (vel g p).1-r.m*(vel g p).2

theorem contL : Continuous r.L := by unfold L S; fun_prop
theorem contS : Continuous r.S := by unfold S; fun_prop
theorem spin_eq (p : Plane) : spin g p = p.1*r.V p + r.c*p.2^2*r.L p := by
  unfold spin wedge V L S
  rw [r.field]; ring

theorem Xsign (h : 0 < spin g p) (hl : r.L p ≤ 0) : 0 < p.1*r.V p := by
  rw [r.spin_eq] at h
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg r.scale.le (sq_nonneg p.2)) hl]

theorem Usign (h : 0 < spin g p) (hl : r.L p < 0) (hx : 0 ≤ p.1) :
    r.m*r.U p < 0 := by
  have he : p.1*(r.m*r.U p) = (r.L p-r.b)*(-r.c*r.S p*r.L p) - r.m^2*spin g p := by
    rw [r.spin_eq]
    unfold U V L S
    rw [r.field]; ring
  have hs : 0 < r.S p := by unfold L at hl; linarith only [hx,hl,r.width]
  have ha := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos r.scale) hs) hl
  have hb := mul_neg_of_neg_of_pos (sub_neg.mpr (hl.trans r.width)) ha
  have hd : p.1*(r.m*r.U p) < 0 := by
    rw [he]; exact sub_neg.mpr (hb.trans (mul_pos (sq_pos_of_ne_zero r.skew) h))
  exact neg_of_mul_neg_right hd hx

theorem dS {z : ℝ → Plane} {l : ℝ} (hh : HasDerivAt z (l • vel g p) 0) :
    HasDerivAt (fun t => r.S (z t)) (l*r.m*r.V p) 0 := by
  have h := (show HasDerivAt (fun t => (z t).2) (l*(vel g p).2) 0 from hh.snd).const_mul r.m
  rw [show r.m*(l*(vel g p).2) = l*r.m*r.V p by unfold V; ring] at h
  exact h

theorem dL {z : ℝ → Plane} {l : ℝ} (hh : HasDerivAt z (l • vel g p) 0) :
    HasDerivAt (fun t => r.L (z t)) (l*r.U p) 0 := by
  have h := ((show HasDerivAt (fun t => (z t).1) (l*(vel g p).1) 0 from hh.fst).add_const r.b).sub
    (r.dS hh)
  rw [show l*(vel g p).1-l*r.m*r.V p = l*r.U p by unfold U V; ring] at h
  exact h

theorem improve (h : localArc g K p) {T : Set Plane} (ht : T ∈ 𝓝 p) (a : ℝ) :
    ∃ q ∈ K, q ∈ T ∧ (a*r.U p < 0 → r.L q < r.L p) ∧
      (0 < a*r.m*r.V p → r.S p < r.S q) ∧ (a*r.m*r.V p < 0 → r.S q < r.S p) := by
  obtain ⟨z,he,hz,hd⟩ := step h a
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ T :=
    (hd.continuousAt.eventually (he.symm ▸ ht)).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), a*r.U p < 0 → r.L (z t) < r.L p := by
    by_cases hh : a*r.U p < 0
    · exact (steps_down (r.dL hd) (congrArg r.L he) hh).mono (fun _ h _ => h)
    simp only [hh,false_implies,eventually_true]
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < a*r.m*r.V p → r.S p < r.S (z t) := by
    by_cases hh : 0 < a*r.m*r.V p
    · exact (steps_up (r.dS hd) (congrArg r.S he) hh).mono (fun _ h _ => h)
    simp only [hh,false_implies,eventually_true]
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), a*r.m*r.V p < 0 → r.S (z t) < r.S p := by
    by_cases hh : a*r.m*r.V p < 0
    · exact (steps_down (r.dS hd) (congrArg r.S he) hh).mono (fun _ h _ => h)
    simp only [hh,false_implies,eventually_true]
  obtain ⟨t,ht⟩ := (hm.and (hl.and (hs.and hu))).exists
  exact ⟨z t,hz _,ht⟩

end Rail
end Chambers.Wheel
