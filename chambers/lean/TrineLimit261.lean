import TrineRate261
import TrineEnergy261

/-! A test uniform over a finite interval of the leading
coefficient near root coincidence. The degenerate limiting
field is used only to test strict inequalities. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open FourRoots
variable (w : Data)

def vary (t k : ℝ) : Data := ⟨k,w.C+t*(w.A-w.C),w.C+t*(w.B-w.C),w.C,w.v,t*w.d⟩
def j := w.k/(w.k+1)
def test := w.A-w.v-w.j*(w.B+w.C)
def stable := 0 < w.U₂ w.v ∧ w.test < 0 ∧ w.cut w.j 0 < 0
def slack := (w.row 1).A*w.k+(w.row 1).B-(w.row 1).D*Real.sqrt w.k

theorem vary_start (t : ℝ) : w.vary t w.k=w.shrink t := rfl
theorem coincide (k : ℝ) : w.vary 0 k=⟨k,w.C,w.C,w.C,w.v,0⟩ := by simp [vary]

theorem fraction {k : ℝ} (hk : 1 < k) : 0 < k/(k+1) ∧ k/(k+1) < 1 ∧ 1 < 2*(k/(k+1)) := by
  have ht : 0 < k+1 := by linarith
  exact ⟨div_pos (zero_lt_one.trans hk) ht,(div_lt_one ht).mpr (by linarith),
    by rw [←mul_div_assoc,lt_div_iff₀ ht]; linarith⟩

variable {w} {t k : ℝ}
theorem stable.barrier (h : w.stable) (hk : 1 < w.k) : w.Barrier w.j := by
  obtain ⟨ha,hb,_⟩ := fraction hk
  refine ⟨ha,?_⟩
  intro v hv
  have he : (w.k+1)*w.j=w.k := mul_div_cancel₀ _ (show w.k+1≠0 by linarith)
  rw [show w.cut w.j v=w.k*(1-w.j)*w.test*v+w.cut w.j 0 by unfold cut test;rw [he];ring]
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg
      (mul_pos (zero_lt_one.trans hk) (sub_pos.mpr hb)) h.2.1).le hv) h.2.2

theorem Good.vary (h : w.Good) (ht : 0 < t) (hk : 1 < k) (hs : (w.vary t k).stable) : (w.vary t k).Good := by
  obtain ⟨_,ha,hb,hc,hv,hd⟩ := h.bounds.shrink ht
  exact ⟨hk,ha,hb,hc,hv,hd,hs.1⟩

theorem Good.limit (h : w.Good) (hk : 1 < k) : (w.vary 0 k).stable := by
  rw [coincide]
  let z : Data := ⟨k,w.C,w.C,w.C,w.v,0⟩
  change z.stable
  obtain ⟨ha,hb,hc⟩ : 0 < z.j ∧ z.j < 1 ∧ 1 < 2*z.j := fraction hk
  have ht := sub_pos.mpr hk
  have hk' := zero_lt_one.trans hk
  refine ⟨?_,?_,?_⟩
  · rw [show z.U₂ z.v = (w.v+w.C)*((k+1)*w.v+(k-1)*w.C) by unfold U₂ N z;ring]
    exact mul_pos (add_pos h.v h.hC) (add_pos (mul_pos (add_pos hk' zero_lt_one) h.v) (mul_pos ht h.hC))
  · change w.C-w.v-z.j*(w.C+w.C)<0
    linarith only [h.v,mul_lt_mul_of_pos_right hc h.hC]
  have he (u : ℝ) : z.cut u 0 = (u-1)*((k-1)*u*w.C^2+k*w.C*w.v) := by
    unfold cut m N z;ring
  rw [he]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hb) (add_pos (mul_pos (mul_pos ht ha) (sq_pos_of_pos h.hC))
    (mul_pos (mul_pos hk' h.hC) h.v))

theorem Good.uniform (h : w.Good) (b : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ k ∈ Icc w.k b, (w.vary t k).stable := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro k hk
  have hk' := h.k.trans_le hk.1
  have hl := h.limit hk'
  let z := fun p : Plane => w.vary p.1 p.2
  have hn : k+1 ≠ 0 := by linarith
  have h₁ : ContinuousAt (fun p => (z p).U₂ (z p).v) (0,k) := by
    unfold U₂ N z Data.vary;dsimp only; fun_prop
  have h₂ : ContinuousAt (fun p => (z p).test) (0,k) := by
    unfold test j z Data.vary;dsimp only;fun_prop (disch := exact hn)
  have h₃ : ContinuousAt (fun p => (z p).cut (z p).j 0) (0,k) := by
    unfold cut m N j z Data.vary;dsimp only; fun_prop (disch := exact hn)
  exact (continuousAt_const.eventually_lt h₁ hl.1).and
    ((h₂.eventually_lt continuousAt_const hl.2.1).and (h₃.eventually_lt continuousAt_const hl.2.2))

theorem Good.large (h : w.Good) : ∃ b ≥ w.k, 0 < (w.vary 0 b).slack := by
  let z := (w.vary 0 1).row 1
  have ha : 0 < z.A := by
    rw [show z.A=(w.v+w.C)^2 by unfold z;rw [coincide];unfold Row.A row;ring]
    exact sq_pos_of_pos (add_pos h.v h.hC)
  let l := w.k+(|z.D|+|z.B|)/z.A
  have hl : w.k ≤ l := le_add_of_nonneg_right (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) ha.le)
  have hh := h.k.trans_le hl
  have he : z.D+|z.B|<z.A*l := by
    unfold l
    rw [mul_add,mul_div_cancel₀ _ ha.ne']
    linarith only [le_abs_self z.D,mul_pos ha h.posK]
  refine ⟨l^2,hl.trans (by nlinarith only [hh]),?_⟩
  change 0 < z.A*l^2+z.B-z.D*Real.sqrt (l^2)
  rw [Real.sqrt_sq (zero_lt_one.trans hh).le]
  linarith only [mul_lt_mul_of_pos_right he (zero_lt_one.trans hh),neg_le_abs z.B,
    le_mul_of_one_le_right (abs_nonneg z.B) hh.le]

theorem Good.narrow (h : w.Good) : ∃ t ∈ Ioo (0:ℝ) 1, ∃ b ≥ w.k,
    0 < (w.vary t b).slack ∧ ∀ k ∈ Icc w.k b, (w.vary t k).stable := by
  obtain ⟨b,hb,hb'⟩ := h.large
  have hc : Continuous (fun t => (w.vary t b).slack) := by
    unfold slack Row.A Row.B Row.D Row.P Row.R row Data.vary;dsimp only;fun_prop
  have ht := (continuousAt_const.eventually_lt hc.continuousAt hb').and (h.uniform b)
  obtain ⟨t,ht,hh⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,b,hb,hh⟩

end Chambers.Trine.Data