import SkiesForce261

/-! For the repelling-time convention the divergence integral is
strictly positive on every return over the extreme branch. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open FourCycles FourCycles.Perko.Chart FourCycles.Response
variable {c : Perko.Chart} {L : Loop c.field} {r : Visits L}

theorem sign_change (r : Visits L) {i : ℝ} (h : ∀ x ∈ Icc r.l r.h, 0 ≤ i*c.damping x)
    {x : ℝ} (hx : x ∈ Ioo r.l r.h) (hn : i*c.damping x ≠ 0) : False := by
  obtain ⟨E,he,hd⟩ := periodic_energy L
  have hr (t : ℝ) := (hd t).const_mul i
  have hm : Monotone (fun t => i*E t) := by
    apply monotone_of_deriv_nonneg (fun t => (hr t).differentiableAt)
    intro t
    rw [(hr t).deriv,←mul_assoc]
    exact mul_nonneg (h _ (r.all _)) (sq_nonneg _)
  have ho (a b : ℝ) : i*E a ≤ i*E b := by
    obtain ⟨t,ht,hv⟩ := he.exists_mem_Ioc L.pos b a
    rw [hv];exact hm ht.1.le
  have ha : (fun t => i*E t) = fun _ => i*E 0 := funext fun t => le_antisymm (ho _ _) (ho _ _)
  have hv := (hr (r.u x)).deriv
  have hy : y L (r.u x)=x := r.uy _ (Ioo_subset_Icc_self hx)
  rw [ha,deriv_const,scaled_eq,hy,←mul_assoc] at hv
  exact (mul_ne_zero hn (pow_ne_zero 2
    (mul_pos (speed_pos (r.low.trans hx.1)) (r.uv x hx)).ne')) hv.symm

namespace Model
variable {b : Model c} (a : b.Factor)

theorem Factor.signs {x : ℝ} (hx : b.right x⁻¹) :
    (x < a.v⁻¹ → c.damping x < 0) ∧ (a.v⁻¹ < x → 0 < c.damping x) := by
  have he := b.damp _ hx.1
  rw [inv_inv,a.id] at he
  have hp := sub_pos.mpr (a.ineq₁.trans hx.2)
  constructor
  · intro h
    have ht := (inv_lt_inv₀ hx.1 a.ineq₂.1).mp (by rwa [inv_inv])
    exact neg_of_mul_neg_right (he.trans_lt (neg_neg_of_pos (mul_pos (mul_pos b.k' (sub_pos.mpr ht)) hp))) hx.1.le
  intro h
  have ht := (inv_lt_inv₀ a.ineq₂.1 hx.1).mp (by rwa [inv_inv])
  exact pos_of_mul_pos_right (he.symm ▸ neg_pos.mpr (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg b.k' (sub_neg.mpr ht)) hp)) hx.1.le

theorem Factor.middle (ha : ∀ x ∈ Icc r.l r.h, b.right x⁻¹) :
    a.v⁻¹ ∈ Ioo r.l r.h := by
  have hz : c.damping a.v⁻¹=0 := by
    have := b.damp _ a.ineq₂.1
    rw [a.id,sub_self,mul_zero,zero_mul,neg_zero] at this
    exact (mul_eq_zero.mp this).resolve_left a.ineq₂.1.ne'
  obtain ⟨x,h₁,h₂⟩ := exists_between r.lh
  have hx := ha x ⟨h₁.le,h₂.le⟩
  constructor
  · by_contra! hn
    apply sign_change r (i:=1) _ (x:=x) ⟨h₁,h₂⟩ (mul_ne_zero one_ne_zero ((a.signs hx).2 (hn.trans_lt h₁)).ne')
    intro y hy
    rcases (hn.trans hy.1).eq_or_lt with he|he
    · simp [←he,hz]
    exact mul_nonneg zero_le_one ((a.signs (ha y hy)).2 he).le
  by_contra! hn
  apply sign_change r (i:= -1) _ (x:=x) ⟨h₁,h₂⟩ (mul_ne_zero (by norm_num) ((a.signs hx).1 (h₂.trans_le hn)).ne)
  intro y hy
  rcases (hy.2.trans hn).eq_or_lt with he|he
  · simp [he,hz]
  exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) ((a.signs (ha y hy)).1 he).le

include a in
theorem Factor.integrated (ha : ∀ x ∈ Icc r.l r.h, b.right x⁻¹) :
    0 < ∫ t in 0..L.T, c.field.trace (L.z t) := by
  have hm := a.middle ha
  let s : Scheme r := ⟨a.v⁻¹,hm,fun x hx => (a.signs (ha x ⟨hx.1,(hx.2.trans hm.2).le⟩)).1 hx.2,
    fun x hx => (a.signs (ha x ⟨(hm.1.trans hx.1).le,hx.2⟩)).2 hx.1⟩
  have hi (x : ℝ) (hx : x ∈ Ico r.l s.m) : b.right x⁻¹ ∧ a.v<x⁻¹ := by
    have hh := ha x ⟨hx.1,(hx.2.trans hm.2).le⟩
    exact ⟨hh,(inv_lt_inv₀ hh.1 a.ineq₂.1).mp (by rw [inv_inv];exact hx.2)⟩
  have he (x : ℝ) (hx : x ∈ Ioc s.m r.h) : b.right x⁻¹ ∧ x⁻¹<a.v := by
    have hh := ha x ⟨(hm.1.trans hx.1).le,hx.2⟩
    exact ⟨hh,(inv_lt_inv₀ a.ineq₂.1 hh.1).mp (by rw [inv_inv];exact hx.1)⟩
  apply s.integrated
  · intro x hx
    simpa only [inv_inv] using a.force_pos (he x hx).1 (he x hx).2
  · intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hxy
    · exact le_rfl
    have hp := a.force_pos (he y hy).1 (he y hy).2
    have ht := (inv_lt_inv₀ (inv_pos.mp (he y hy).1.1) (inv_pos.mp (he x hx).1.1)).mpr hxy
    simpa only [inv_inv] using (a.force_lt (he y hy).1 ht (.inl (he x hx).2) hp).le
  intro x hx y hy hyx hp
  have ht := (inv_lt_inv₀ (inv_pos.mp (hi x hx).1.1) (inv_pos.mp (hi y hy).1.1)).mpr hyx
  simpa only [inv_inv] using a.force_lt (hi x hx).1 ht (.inr (hi x hx).2) (by rwa [inv_inv])

theorem integrated (b : Model c) (r : Visits L) (hr : -b.q < r.h⁻¹)
    (hb : poly c (-b.q)<0) (hw : 0 < poly c b.w) :
    0 < ∫ t in 0..L.T, c.field.trace (L.z t) := by
  have ha (x : ℝ) (hx : x ∈ Icc r.l r.h) : b.right x⁻¹ :=
    ⟨inv_pos.mpr (r.low.trans_le hx.1),hr.trans_le ((inv_le_inv₀ (r.low.trans r.lh) (r.low.trans_le hx.1)).mpr hx.2)⟩
  obtain ⟨t,ht⟩ := damping_zero L
  have hv := ha (y L t) (r.all t)
  have he := b.damp _ hv.1
  rw [inv_inv,ht,mul_zero] at he
  obtain ⟨a,_⟩ := b.factors hb hw hv (neg_eq_zero.mp he.symm)
  exact a.integrated ha

end Model
end Chambers.Skies
