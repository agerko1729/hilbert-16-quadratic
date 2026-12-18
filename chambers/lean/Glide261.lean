import SweepTilt261
import RailShift261

/-! The residual line in homogeneous coordinates. A rotating
arc on its wrong side cannot exit through a regular point. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {g : Coeff} {q : Space} {z : ℝ → Space} {e : ℝ} (r : Rail g)

def H (q : Space) := q.1.1+r.b*q.2-r.m*q.1.2
def cross (g : Coeff) (q : Space) := wedge q.1 (hom g q.1 q.2)
def Bad (r : Rail g) (e : ℝ) : Set Space := {q | 0 < e*r.m*q.1.1 ∧ r.H q < 0}

theorem cH : Continuous r.H := by unfold H; fun_prop
theorem open_bad (e : ℝ) : IsOpen (r.Bad e) :=
  (isOpen_lt continuous_const (continuous_const.mul (continuous_fst.comp continuous_fst))).inter
    (isOpen_lt r.cH continuous_const)

theorem hfield (q : Space) : (hom g q.1 q.2).1 = -r.c*q.1.2*r.H q := by
  have he : g 0 = 0 := by simpa [vel,hom] using r.field (0,0)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := r.coefficients
  simp [hom,he,h₁,h₂,h₃,h₄,h₅,H]; ring

theorem hsign (hm : 0 < cross g q) (hl : r.H q ≤ 0) :
    0 < q.1.1*(hom g q.1 q.2).2 := by
  unfold cross wedge at hm
  rw [r.hfield] at hm
  linarith only [hm,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg r.scale.le (sq_nonneg q.1.2)) hl]

theorem affH (hw : q.2 ≠ 0) : r.H q = q.2*r.L (affine q) := by
  unfold H L S affine; field_simp

theorem speedH (hw : q.2 ≠ 0) : hom g q.1 q.2 = q.2^2 • vel g (affine q) := by
  ext <;> simp [hom,vel,affine] <;> field_simp

theorem crossH (hw : q.2 ≠ 0) : cross g q = q.2^3*spin g (affine q) := by
  rw [cross,speedH hw,wedge_scale₂]
  unfold spin affine wedge
  field_simp

structure Glide (g : Coeff) (e : ℝ) (z : ℝ → Space) : Prop where
  ne : e ≠ 0
  turns : ∀ t, 0 < cross g (z t)
  rate : ∀ t, ∃ s : ℝ, HasDerivAt z
    (e • hom g (z t).1 (z t).2 + s • (z t).1,s*(z t).2) t

theorem Glide.cont (h : Glide g e z) : Continuous z := continuous_iff_continuousAt.mpr
  (fun t => (h.rate t).choose_spec.continuousAt)

theorem Glide.reverse (h : Glide g e z) : Glide g (-e) (fun t => z (-t)) := by
  refine ⟨neg_ne_zero.mpr h.ne,fun t => h.turns (-t),?_⟩
  intro t
  obtain ⟨s,hs⟩ := h.rate (-t)
  refine ⟨-s,(hs.scomp t (hasDerivAt_neg _)).congr_deriv ?_⟩
  ext <;> simp <;> ring

theorem dx {t : ℝ} (h : HasDerivAt z q t) : HasDerivAt (fun t => (z t).1.1) q.1.1 t := h.fst.fst
theorem dy {t : ℝ} (h : HasDerivAt z q t) : HasDerivAt (fun t => (z t).1.2) q.1.2 t := h.fst.snd
theorem dw {t : ℝ} (h : HasDerivAt z q t) : HasDerivAt (fun t => (z t).2) q.2 t := h.snd

theorem Glide.affine_rate (h : Glide g e z) {t : ℝ} (hw : (z t).2 ≠ 0) :
    HasDerivAt (affine ∘ z) ((e*(z t).2) • vel g (affine (z t))) t := by
  obtain ⟨s,hs⟩ := h.rate t
  rw [speedH hw] at hs
  refine (((dx hs).div (dw hs) hw).prodMk ((dy hs).div (dw hs) hw)).congr_deriv ?_
  ext <;> simp <;> field_simp <;> ring

theorem wrong_turn {t : ℝ} (h : Glide g e z) (hp : 0 ≤ e*r.m*(z t).1.1) (he : r.H (z t) = 0) :
    deriv (r.H ∘ z) t < 0 := by
  obtain ⟨s,hs⟩ := h.rate t
  have hv := r.hsign (h.turns t) he.le
  have hp' := hp.lt_of_ne' (mul_ne_zero (mul_ne_zero h.ne r.skew) (left_ne_zero_of_mul hv.ne'))
  have ht : 0 < e*r.m*(hom g (z t).1 (z t).2).2 := Node.Pair.Patch.sign_cross
    (k:=(z t).1.1) (by rwa [mul_comm]) hv
  have hd : HasDerivAt (r.H ∘ z) (-(e*r.m*(hom g (z t).1 (z t).2).2)) t := by
    refine (((dx hs).add ((dw hs).const_mul r.b)).sub ((dy hs).const_mul r.m)).congr_deriv ?_
    simp [r.hfield,he]
    unfold H at he
    linear_combination s*he
  rw [hd.deriv]
  exact neg_neg_of_pos ht

theorem persists {s t : ℝ} (h : Glide g e z) (hp : z s ∈ r.Bad e) (hs : s ≤ t) :
    z t ∈ r.Bad e := by
  by_contra ht
  let T := Icc s t ∩ z ⁻¹' (r.Bad e)ᶜ
  have hc : IsCompact T := isCompact_Icc.inter_right ((r.open_bad _).isClosed_compl.preimage h.cont)
  obtain ⟨v,⟨hv,he⟩,hj⟩ := hc.exists_isLeast ⟨t,⟨hs,le_rfl⟩,ht⟩
  have hs' : s < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact he hp)
  have hm : ∀ᶠ u in 𝓝[<] v, z u ∈ r.Bad e := by
    filter_upwards [Ioo_mem_nhdsLT hs'] with u hu
    by_contra ht
    exact hu.2.not_ge (hj ⟨⟨hu.1.le,hu.2.le.trans hv.2⟩,ht⟩)
  have hL : r.H (z v) ≤ 0 := le_of_tendsto
    ((r.cH.comp h.cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hm.mono fun _ hh => hh.2.le)
  have hh : Continuous (fun t => e*r.m*(z t).1.1) := continuous_const.mul h.cont.fst.fst
  have hx : 0 ≤ e*r.m*(z v).1.1 := ge_of_tendsto
    (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hm.mono fun _ hh => hh.1.le)
  have hx' := hx.lt_of_ne' (mul_ne_zero (mul_ne_zero h.ne r.skew)
    (left_ne_zero_of_mul (r.hsign (h.turns v) hL).ne'))
  have hz := le_antisymm hL (le_of_not_gt fun hl => he ⟨hx',hl⟩)
  have hd := r.wrong_turn h hx hz
  have hd' := (differentiableAt_of_deriv_ne_zero hd.ne).hasDerivAt.neg
  have ht := (rising_sign (hd'.deriv.symm ▸ neg_pos.mpr hd) (by simp [hz])).2
  obtain ⟨a,ha,ha'⟩ := (ht.and hm).exists
  exact (neg_neg_iff_pos.mp ha).not_gt ha'.2

end Chambers.Wheel.Rail