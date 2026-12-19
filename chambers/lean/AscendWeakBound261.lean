/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Coercivity on the weak branches: one orbit suffices. -/
import AscendPositiveWeak261
open Set FourCycles FourCycles.Saddle
noncomputable section
namespace ChamberWeakBound

variable {p : Params} {l n a b B x : ℝ}
structure Match (p : Params) (l n : ℝ) : Prop where
  lo : 0 < l
  left : l < p.A
  right : p.A < n
  equalF : F p l=F p n
  equalJ : p.θ*(S p n-S p l)=p.β*(J p n-J p l)

theorem orbit (hp : p.saddleRange) (hq : -1 < p.q) (hz : p.α=0)
    (L : Loop p.field) (hL : ∀ t, 0 < (L.z t).2) :
    ∃ l n, Match p l n := by
  obtain ⟨d⟩ := upper_twoArcs L hp.1 hp.2.2.2 hL
  obtain ⟨l,n,hl,hlA,hAn,he,hw⟩ := (d.paired hp).matched.1
  rw [height_eq p hq.ne'] at he
  have hf : F p l=F p n := by linarith only [he]
  refine ⟨l,n,hl,hlA,hAn,hf,?_⟩
  have hk : p.k ≠ 0 := hp.2.1
  have hb : 1+p.q ≠ 0 := by linarith only [hq]
  rw [force_regular p hp.1 hk hp.2.2.1 hb hp.2.2.2 hl hlA.ne,
    force_regular p hp.1 hk hp.2.2.1 hb hp.2.2.2 (hp.1.trans hAn) hAn.ne',
    hz,hf] at hw
  linarith only [hw]

theorem powers (hx : 0 < x) : S p x=x*x^(-p.q) := by
  rw [S,Params.k,sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one]

theorem pressure (hx : 0 < x) : J p x=x^(-p.q)-x^(-p.q)/(1+x) := by
  rw [J,powers hx];field_simp;ring

theorem primitive (hx : 0 < x) :
    F p x= -S p x/p.k + (1-p.A)/p.q*x^(-p.q) - p.A/(1+p.q)*x^(-1-p.q) := by
  rw [F,K,powers hx,show -1-p.q= -p.q-1 by ring,Real.rpow_sub hx,Real.rpow_one]
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  field_simp

namespace Match
variable (h : Match p l n)
include h

theorem order : l < n := h.left.trans h.right
theorem pos : 0 < n := h.lo.trans h.order
theorem rise (hk : 0 < p.k) : 0 < S p n-S p l :=
  sub_pos.mpr (Real.rpow_lt_rpow h.lo.le h.order hk)

theorem bits (hk : 0 < p.k) (ht : 0 < p.θ) (hb : 0 < p.β) :
    J p l < J p n ∧ (1+n)*p.θ < p.β := by
  have hl := h.lo
  have hn := h.pos
  have hu := h.rise hk
  have he := h.equalJ
  have hm : 0 < J p n-J p l := pos_of_mul_pos_right (he ▸ mul_pos ht hu) hb.le
  refine ⟨sub_pos.mp hm,?_⟩
  have hd : (1+n)*(J p n-J p l) < S p n-S p l := by
    unfold J
    field_simp
    linarith only [mul_pos (S_pos p hl) (sub_pos.mpr h.order)]
  have hz := mul_lt_mul_of_pos_left hd hb
  have hf := congrArg (fun s=>s*(1+n)) he
  exact lt_of_mul_lt_mul_right (by linarith only [hz,hf]) hu.le
end Match


def gain (p : Params) := p.k*(p.k/p.q)^(-1-p.q)/(2*(1+p.q))

namespace Match
variable (h : Match p l n)
include h

theorem before (hq : 0 < p.q) (hj : J p l < J p n) : l < p.k/p.q := by
  by_contra! hd
  have hh : AntitoneOn (J p) (Ici l) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro y hy
      exact (J_deriv p (h.lo.trans_le hy)).continuousAt.continuousWithinAt
    · intro y hy
      exact (J_deriv p (h.lo.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt
    intro y hy
    have hm := (interior_subset hy)
    have hz := h.lo.trans_le hm
    rw [(J_deriv p hz).deriv,Jd]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (S_pos p hz).le
        (by linarith only [(div_le_iff₀ hq).mp (hd.trans hm)])) (by positivity)
  exact hj.not_ge (hh (mem_Ici.mpr le_rfl) h.order.le h.order.le)

theorem growth (hq : 0 < p.q) (hk : 0 < p.k) (hA : 1 ≤ p.A) (hm : l < p.k/p.q)
    (hs : 2*(p.k/p.q) ≤ p.A) :
    p.A*gain p < S p n := by
  have hl := h.lo
  have hn := h.pos
  have hu : 2*l ≤ n := by linarith only [hm,hs,h.right]
  have hz := Real.rpow_le_rpow_of_nonpos hl h.order.le (neg_nonpos.mpr hq.le)
  have hb : 2*n^(-1-p.q) ≤ l^(-1-p.q) := by
    rw [show -1-p.q= -p.q-1 by ring,Real.rpow_sub_one hn.ne',Real.rpow_sub_one hl.ne']
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*l),
      mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hl.le (-p.q))]
  have ho : (p.k/p.q)^(-1-p.q) ≤ l^(-1-p.q) :=
    Real.rpow_le_rpow_of_nonpos hl hm.le (by linarith only [hq])
  have he := h.equalF
  rw [primitive hl,primitive hn] at he
  have hc := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hA) hq.le) (sub_nonneg.mpr hz)
  have h₀ := mul_le_mul_of_nonneg_left
    (show (p.k/p.q)^(-1-p.q)/2 ≤ l^(-1-p.q)-n^(-1-p.q) by linarith only [ho,hb])
    (show 0 ≤ p.A/(1+p.q) by positivity)
  have hl' : 0 < S p l/p.k := div_pos (S_pos p hl) hk
  have hn' : p.A/(1+p.q)*((p.k/p.q)^(-1-p.q)/2) < S p n/p.k := by
    simp only [neg_div] at he
    linarith only [he,hc,h₀,hl']
  calc
    _ = (p.A/(1+p.q)*((p.k/p.q)^(-1-p.q)/2))*p.k := by unfold gain;field_simp
    _ < S p n := (lt_div_iff₀ hk).mp hn'
end Match

def ceiling (p : Params) (B : ℝ) :=
  max (max 1 (2*(p.k/p.q))) (((B/p.θ)^p.k/gain p)^p.q⁻¹)

theorem positive (hA : 0 < p.A) (hq : 0 < p.q) (hk : p.q<1)
    (ht : 0 < p.θ) (hb : 0 < p.β) (hz : p.α=0)
    (L : Loop p.field) (hL : ∀ t, 0 < (L.z t).2) (hs : p.β ≤ B*p.A) :
    p.A < ceiling p B := by
  by_cases ha : p.A < max 1 (2*(p.k/p.q))
  · exact ha.trans_le (le_max_left _ _)
  have hk' : 0 < p.k := sub_pos.mpr hk
  obtain ⟨l,n,h⟩ := orbit (p.saddleRange_of_positive hA hq hk) (by linarith only [hq]) hz L hL
  obtain ⟨hj,ht'⟩ := h.bits hk' ht hb
  have hu := h.growth hq hk' ((le_max_left _ _).trans (le_of_not_gt ha))
    (h.before hq hj) ((le_max_right _ _).trans (le_of_not_gt ha))
  have hB := pos_of_mul_pos_left (hb.trans_le hs) hA.le
  have hG : 0 < gain p := by unfold gain;positivity
  have he : n < (B/p.θ)*p.A := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ ht];linarith only [ht',hs,ht]
  have ht'' := Real.rpow_lt_rpow h.pos.le he hk'
  rw [Real.mul_rpow (by positivity) hA.le] at ht''
  have hh : p.A^p.q*p.A^p.k=p.A := by
    rw [←Real.rpow_add hA,show p.q+p.k=1 by unfold Params.k;ring, Real.rpow_one]
  have hi : p.A^p.q*gain p < (B/p.θ)^p.k := by
    apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hA.le p.k)
    calc
      _ = p.A*gain p := by rw [mul_right_comm,hh]
      _ < _ := hu.trans ht''
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact (Real.lt_rpow_inv_iff_of_pos hA.le (by positivity) hq).mpr ((lt_div_iff₀ hG).mpr hi)


namespace Match
variable (h : Match p l n)
include h

theorem negative_power (hq : p.q<0) (hQ : -1 < p.q) (hA : 1 < p.A) :
    (p.A-1)*p.k*(n^(-p.q)-l^(-p.q)) ≤ -p.q*(S p n-S p l) := by
  have he := h.equalF
  rw [primitive h.lo,primitive h.pos] at he
  have hk : 0 < p.k := by unfold Params.k;linarith only [hq]
  have hv : 0 < 1+p.q := by linarith only [hQ]
  have hd : n^(-1-p.q) ≤ l^(-1-p.q) :=
    Real.rpow_le_rpow_of_nonpos h.lo h.order.le (by linarith only [hQ])
  have hx : 0 ≤ p.A/(1+p.q)*(l^(-1-p.q)-n^(-1-p.q)) := by positivity
  have hn : 0 < -p.q := neg_pos.mpr hq
  have ht : (p.A-1)*(n^(-p.q)-l^(-p.q))/(-p.q) ≤ (S p n-S p l)/p.k := by
    simp only [div_eq_mul_inv,inv_neg] at he hx ⊢
    linarith only [he,hx]
  linarith only [(div_le_div_iff₀ hn hk).mp ht]

theorem residual (hq : p.q<0) (hQ : -1 < p.q) (hA : 1 < p.A) :
    (l^(-p.q)/(1+l)-n^(-p.q)/(1+n))*S p p.A ≤ 2*(S p n-S p l) := by
  have h₀ := h.lo
  have hn := h.pos
  have ha := h₀.trans h.left
  have hh := neg_pos.mpr hq
  have hn' := Real.rpow_pos_of_pos hn (-p.q)
  have hl := Real.rpow_lt_rpow h₀.le h.order hh
  have hm := S_pos p ha
  have eq : n^(-p.q)*(n-l) ≤ S p n-S p l := by
    rw [powers h₀,powers hn]
    linarith only [mul_lt_mul_of_pos_left hl h₀]
  by_cases hu : l ≤ p.A/2
  · have hp : l^(-p.q) ≤ 1+l := by
      by_cases hj : 1 ≤ l
      · have he := Real.rpow_le_rpow_of_exponent_le hj (show -p.q ≤ 1 by linarith only [hQ])
        rw [Real.rpow_one] at he
        linarith only [he]
      have he := Real.rpow_le_one h₀.le (le_of_not_ge hj) hh.le
      linarith only [he,h₀]
    have he : l^(-p.q)/(1+l)-n^(-p.q)/(1+n) ≤ 1 := by
      have ha := (div_le_one (by positivity : 0 < 1+l)).mpr hp
      linarith only [ha,div_pos hn' (by positivity : 0 < 1+n)]
    have hv : S p p.A ≤ 2*(S p n-S p l) := by
      rw [powers ha]
      have ha' := Real.rpow_lt_rpow ha.le h.right hh
      linarith only [eq,mul_lt_mul_of_pos_left ha' ha,
        mul_lt_mul_of_pos_right (show p.A < 2*(n-l) by linarith only [hu,h.right]) hn']
    exact (mul_le_of_le_one_left hm.le he).trans hv
  have hp := lt_of_not_ge hu
  have ht : S p p.A ≤ p.A^2 := by
    unfold S
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hA.le (by unfold Params.k;linarith only [hQ])
  have hk : 0 < p.k := by unfold Params.k;linarith only [hq]
  have hd : 0 < (1+l)*(1+n) := by positivity
  have hv : S p p.A ≤ 2*((1+l)*(1+n)) := by
    have he := mul_lt_mul_of_pos_right h.right ha
    linarith only [ht,he,mul_lt_mul_of_pos_right hp hn,hn,h₀]
  have he : l^(-p.q)/(1+l)-n^(-p.q)/(1+n) ≤ (S p n-S p l)/((1+l)*(1+n)) := by
    field_simp
    linarith only [eq,mul_lt_mul_of_pos_right hl (by positivity : 0 < 1+n)]
  calc
    _ ≤ (S p n-S p l)/((1+l)*(1+n))*S p p.A := mul_le_mul_of_nonneg_right he hm.le
    _ ≤ (S p n-S p l)/((1+l)*(1+n))*(2*((1+l)*(1+n))) :=
      mul_le_mul_of_nonneg_left hv (div_nonneg (h.rise hk).le hd.le)
    _ = _ := by field_simp

theorem secant (hq : p.q<0) (hQ : -1<p.q) (hA : 1<p.A) :
    D p l n ≤ -p.q/((p.A-1)*p.k)+2/S p p.A := by
  have hk : 0 < p.k := by unfold Params.k;linarith only [hq]
  have hm := h.rise hk
  have hd : 0 < (p.A-1)*p.k := by positivity
  have hs := S_pos p (h.lo.trans h.left)
  have h₁ : (n^(-p.q)-l^(-p.q))/(S p n-S p l) ≤ -p.q/((p.A-1)*p.k) :=
    (div_le_div_iff₀ hm hd).mpr (by linarith only [h.negative_power hq hQ hA])
  have h₂ := (div_le_div_iff₀ hm hs).mpr (h.residual hq hQ hA)
  unfold D
  rw [pressure h.pos,pressure h.lo]
  convert add_le_add h₁ h₂ using 1;ring

end Match


def limit (p : Params) (B : ℝ) := max 2 ((4*B/(p.k*p.θ+p.q*B))^(-p.q)⁻¹)

theorem negative (hA : 0 < p.A) (hq : -1/2 < p.q) (hn : p.q<0)
    (ht : 0 < p.θ) (hb : 0 < p.β) (hz : p.α=0)
    (L : Loop p.field) (hL : ∀ t, 0 < (L.z t).2)
    (hs : p.β ≤ B*p.A) (hd : -p.q*B < p.k*p.θ) :
    p.A < limit p B := by
  by_cases ha : p.A < 2
  · exact ha.trans_le (le_max_left _ _)
  have ha' : 1 < p.A := by linarith only [ha]
  have hH : -1 < p.q := by linarith only [hq]
  have hk : 0 < p.k := by unfold Params.k;linarith only [hn]
  have hp : p.saddleRange := ⟨hA,hk.ne',hn.ne,by linarith only [hq]⟩
  have hB := pos_of_mul_pos_left (hb.trans_le hs) hA.le
  have hh := neg_pos.mpr hn
  have hC : 0 < p.k*p.θ+p.q*B := by linarith only [hd]
  obtain ⟨l,n,h⟩ := orbit hp hH hz L hL
  have ho := h.rise hk
  have he : p.θ=p.β*D p l n := by
    unfold D
    rw [←mul_div_assoc,eq_div_iff ho.ne']
    exact h.equalJ
  have hj : 0 < D p l n := pos_of_mul_pos_right (he ▸ ht) hb.le
  have hv := h.secant hn hH ha'
  have h₀ : p.θ ≤ B*p.A*(-p.q/((p.A-1)*p.k)+2/S p p.A) :=
    he.le.trans (mul_le_mul hs hv hj.le (by positivity))
  let s := p.A^(-p.q)
  have ss : 0 < s := Real.rpow_pos_of_pos hA _
  have sx : s ≤ 2*(p.A-1) := by
    have h := Real.rpow_le_rpow_of_exponent_le ha'.le (show -p.q ≤ 1 by linarith only [hH])
    rw [Real.rpow_one] at h
    linarith only [h,ha]
  have hp₀ : 0 < p.A-1 := sub_pos.mpr ha'
  have h₁ : p.k*p.θ+p.q*B ≤ -p.q*B/(p.A-1)+2*B*p.k/s := by
    rw [powers hA] at h₀
    calc
      _ ≤ p.k*(B*p.A*(-p.q/((p.A-1)*p.k)+2/(p.A*s)))+p.q*B := by gcongr
      _ = _ := by field_simp;ring
  have h₂ : -p.q*B/(p.A-1) ≤ 2*(-p.q)*B/s := by
    rw [div_le_div_iff₀ hp₀ ss]
    linarith only [mul_le_mul_of_nonneg_left sx (mul_pos hh hB).le]
  have h₃ : p.k*p.θ+p.q*B < 4*B/s := by
    apply lt_of_le_of_lt h₁
    apply lt_of_le_of_lt (add_le_add_left h₂ _)
    rw [←add_div,div_lt_div_iff_of_pos_right ss]
    unfold Params.k
    linarith only [mul_lt_mul_of_pos_right hq hB]
  have h₄ : s < 4*B/(p.k*p.θ+p.q*B) := by
    rw [lt_div_iff₀ hC,mul_comm]
    exact (lt_div_iff₀ ss).mp h₃
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact (Real.lt_rpow_inv_iff_of_pos hA.le (by positivity) hh).mpr h₄


open Filter
open scoped Topology

def penalty (p : Params) := (1+p.q)*p.t^2-p.C
def lower (p : Params) (B c : ℝ) := min (p.t^2/(2*penalty p)) ((p.t^2/(2*B))^(1-c)⁻¹)

theorem slope (hA : 0 < p.A) (hq : 0 < p.q) (hz : p.α=0)
    (L : Loop p.field) (hL : ∀ t, 0 < (L.z t).2) :
    (1+p.A)*(p.t^2/p.A-penalty p) ≤ p.β := by
  have ht : 1+2*p.q ≠ 0 := by positivity
  obtain ⟨d⟩ := upper_twoArcs L hA ht hL
  have hh : p.R p.A=0 := by
    have he : -p.R p.A=0 := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    linarith only [he]
  have hd : Confinement.slope p p.A ≤ 0 := by
    apply le_of_tendsto (Confinement.slope_deriv p hA.ne').tendsto_slope_zero_left
    filter_upwards [Ioo_mem_nhdsLT (show (L.z d.a).2-p.A < 0 by linarith only [d.straddle.1])] with y hy
    have hR := d.restoring_left hz.le (p.A+y) ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    simp only [hh,sub_zero,smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hy.2.le) hR.le
  have he : Confinement.slope p p.A=(1+p.A)*(p.t^2/p.A-penalty p)-p.β := by
    unfold Confinement.slope Confinement.c₁ Confinement.c₂ penalty
    rw [p.interpolate_e hA ht,hz]
    unfold Params.t;field_simp;ring
  linarith only [hd,he]

theorem source (hA : 0 < p.A) (hq : 0 < p.q) (hc : p.C ≤ 0) (hz : p.α=0)
    (L : Loop p.field) (hL : ∀ t, 0 < (L.z t).2)
    (hu : a < 1) (hB : 0 < B) (hs : p.β*p.A^a ≤ B) :
    0 < lower p B a ∧ lower p B a < p.A := by
  have ht : 0 < p.t := by unfold Params.t;positivity
  have hK : 0 < penalty p := by unfold penalty;exact sub_pos.mpr (lt_of_le_of_lt hc (by positivity))
  have hX : 0 < 1-a := sub_pos.mpr hu
  refine ⟨by unfold lower;positivity,?_⟩
  by_cases hh : p.t^2/(2*penalty p) < p.A
  · exact lt_of_le_of_lt (min_le_left _ _) hh
  have h₀ := slope hA hq hz L hL
  have h₁ := (le_div_iff₀ (by positivity : 0 < 2*penalty p)).mp (le_of_not_gt hh)
  have h₂ : p.t^2/2 < p.A*p.β := by
    field_simp at h₀
    linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₁ hA.le,mul_pos hA (sq_pos_of_pos ht)]
  have h₃ : p.t^2/(2*B) < p.A^(1-a) := by
    rw [Real.rpow_sub hA,Real.rpow_one,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs hA.le,
      mul_lt_mul_of_pos_right h₂ (Real.rpow_pos_of_pos hA a)]
  apply lt_of_le_of_lt (min_le_right _ _)
  exact (Real.rpow_inv_lt_iff_of_pos (by positivity) hA.le hX).mpr h₃


def X (p : Params) := p.k*p.A-1-p.q
def label (p : Params) := p.β*Real.sqrt (1+p.A)/(|X p| *Real.sqrt |X p|)
def coeff (k : ℝ) := k*Real.sqrt k

theorem caps (hA : 0 < p.A) (hk : 0 < p.k) (hq : -1 < p.q)
    (hb : 0 < p.β) (hu : label p ≤ B) :
    (0 < X p → p.β ≤ B*coeff p.k*p.A) ∧
    (X p<0 → p.β ≤ B*coeff (1+p.q)) := by
  have HH (hz : X p ≠ 0) : 0 < B ∧ p.β*Real.sqrt (1+p.A) ≤ B*coeff |X p| := by
    have ha : 0 < |X p| := abs_pos.mpr hz
    have h := (div_le_iff₀ (by positivity : 0 < |X p| *Real.sqrt |X p|)).mp hu
    refine ⟨?_,h⟩
    exact lt_of_lt_of_le (by unfold label;positivity) hu
  have he (a b : ℝ) (ha : 0 < a) (hh : a ≤ b) : coeff a ≤ coeff b :=
    mul_le_mul hh (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _) (ha.trans_le hh).le
  constructor
  · intro hx
    obtain ⟨hB,hm⟩ := HH hx.ne'
    rw [abs_of_pos hx] at hm
    have hh : X p ≤ p.k*p.A := by unfold X;linarith only [hq]
    have hy : p.β*Real.sqrt p.A ≤ B*coeff p.k*p.A*Real.sqrt p.A := by
      calc
        _ ≤ p.β*Real.sqrt (1+p.A) := by gcongr;linarith
        _ ≤ B*coeff (X p) := hm
        _ ≤ B*coeff (p.k*p.A) := mul_le_mul_of_nonneg_left (he _ _ hx hh) hB.le
        _ = _ := by unfold coeff;rw [Real.sqrt_mul hk.le];ring
    exact le_of_mul_le_mul_right hy (Real.sqrt_pos.2 hA)
  intro hx
  obtain ⟨hB,hm⟩ := HH hx.ne
  rw [abs_of_neg hx] at hm
  have hh : -X p ≤ 1+p.q := by unfold X;linarith only [mul_pos hk hA]
  have hr : 1 ≤ Real.sqrt (1+p.A) := by
    conv_lhs => rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith only [hA])
  calc
    _ ≤ p.β*Real.sqrt (1+p.A) := le_mul_of_one_le_right hb.le hr
    _ ≤ B*coeff (-X p) := hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (he _ _ (neg_pos.mpr hx) hh) hB.le


/-- Uniform on bounded labels in the positive index rows and on
    labels separated from the upper end in the negative index row. -/
theorem physical (hA : 0 < p.A) (hq : -1/2 < p.q) (hk : p.q < 1)
    (hb : 0 < p.β) (hz : p.α=0) (L : Loop p.field) (hL : ∀ t, 0 < (L.z t).2)
    (hu : label p ≤ B) :
    (0 < p.q → 0 < p.θ → 0 < X p → p.A < ceiling p (B*coeff p.k)) ∧
    (p.q<0 → 0 < p.θ → 0 < X p → B < p.θ/((-p.q)*Real.sqrt p.k) →
      p.A < limit p (B*coeff p.k)) ∧
    (0 < p.q → p.θ<0 → X p<0 →
      0 < lower p (B*coeff (1+p.q)) 0 ∧ lower p (B*coeff (1+p.q)) 0 < p.A) := by
  have hk' : 0 < p.k := sub_pos.mpr hk
  obtain ⟨h₀,h₁⟩ := caps hA hk' (by linarith only [hq]) hb hu
  refine ⟨fun h ht hx => positive hA h hk ht hb hz L hL (h₀ hx),?_,?_⟩
  · intro h ht hx he
    have hq' := neg_pos.mpr h
    have hh := (lt_div_iff₀ (by positivity : 0 < -p.q*Real.sqrt p.k)).mp he
    apply negative hA hq h ht hb hz L hL (h₀ hx)
    unfold coeff
    linarith only [mul_lt_mul_of_pos_left hh hk']
  intro h ht hx
  have hh : 0 ≤ p.γ/p.k := by unfold Params.γ;positivity
  have hc : p.C ≤ 0 := by rw [theta_eq] at ht;linarith only [hh,ht]
  apply source hA h hc hz L hL zero_lt_one (hb.trans_le (h₁ hx))
  simpa only [Real.rpow_zero,mul_one] using h₁ hx

end ChamberWeakBound
